/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SimplyLaced
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Realization
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orthogonal

/-!
# Orthogonal root orbits of a simply laced root system

Let `P` be a finite reduced crystallographic root system over a linearly ordered field `K`, `b` a
simply laced base of `P`, and `σ` an automorphism of `P` permuting `b.support` with pairwise
orthogonal simple orbits (`∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0`).
Following Stembridge's note *Folding by automorphisms*, this file proves Stembridge's Claim 4
(`RootPairing.pairwise_isOrthogonal_orbitIndices`): every root orbit is then pairwise orthogonal.
The proof is a height descent along simple-orbit block reflections
(`RootPairing.exists_weylGroup_comm_and_mem_support_of_isPos`). It then derives per-orbit and
global coroot, reflection, and Cartan formulas valid in every orbit-sum realization
(`OrbitSumRealization`), such as the general fold `RootPairing.orbitSumRealization`.

The descent carries a positive root fixed by `σ` to a simple root fixed by `σ`
(`RootPairing.exists_weylGroup_comm_and_mem_support_of_isPos_of_indexEquiv_eq`). Consequently
every root fixed by `σ` has pairing `-1` with some root fixed by `σ` as soon as every simple root
fixed by `σ` has (`RootPairing.exists_indexEquiv_eq_and_pairing_eq_neg_one`).

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claims 1 and 4, pp. 1–3.
-/

public section

namespace RootPairing

open Finset Function Set TauCeti

/-! ### Single-orbit orthogonality and block reflections -/

section SingleOrbit

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (P : RootPairing ι R M N) [Finite ι]

/-- If `i` has zero Cartan pairing with every other root in its `σ`-orbit, then the entire orbit
`P.orbitIndices σ i` is pairwise orthogonal. -/
theorem pairwise_isOrthogonal_orbitIndices_of_pairing_eq_zero (σ : P.Aut) {i : ι}
    (horth : ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0) :
    (P.orbitIndices σ i : Set ι).Pairwise P.IsOrthogonal := by
  have hp {u v : ι} (hu : u ∈ P.orbitIndices σ i) (hv : v ∈ P.orbitIndices σ i)
      (huv : u ≠ v) : P.pairing u v = 0 := by
    obtain ⟨m, rfl⟩ := (mem_orbitIndices_iff_exists_pow (P := P)).mp hu
    let g : P.Aut := σ ^ m
    have hg_idx : g.indexEquiv = σ.indexEquiv ^ m := by
      rw [← Equiv.indexHom_apply, map_pow, Equiv.indexHom_apply]
    have hv' : g.indexEquiv.symm v ∈ P.orbitIndices σ i := by
      rw [mem_orbitIndices, ← Equiv.Perm.inv_def, hg_idx, ← zpow_natCast, ← zpow_neg,
        Equiv.Perm.sameCycle_zpow_right]
      exact mem_orbitIndices.mp hv
    have hne : i ≠ g.indexEquiv.symm v := fun h ↦
      huv (by rw [← hg_idx, h, _root_.Equiv.apply_symm_apply])
    have hpair := g.toHom.pairing (i := i) (j := g.indexEquiv.symm v)
    rwa [_root_.Equiv.apply_symm_apply, horth _ hv' hne, hg_idx] at hpair
  exact fun _ hj _ hk hjk ↦ ⟨hp hj hk hjk, hp hk hj hjk.symm⟩

/-- For a pairwise-orthogonal `σ`-orbit `P.orbitIndices σ r`, `P.coroot' r (P.orbitSum σ r) = 2`. -/
theorem coroot'_orbitSum_self_of_pairwise (σ : P.Aut) {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal) :
    P.coroot' r (P.orbitSum σ r) = 2 := by
  classical
  rw [orbitSum_def, map_sum, Finset.sum_eq_single r]
  · rw [root_coroot'_eq_pairing, pairing_same]
  · exact fun j hj hjr ↦ by
      rw [root_coroot'_eq_pairing, (hr hj (self_mem_orbitIndices P σ r) hjr).1]
  · exact fun hnot ↦ absurd (self_mem_orbitIndices P σ r) hnot

/-- The product of reflections over a pairwise-orthogonal `σ`-orbit commutes with `σ`. -/
theorem orthogonalProd_orbitIndices_comm_aut (σ : P.Aut) {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal) :
    (P.orthogonalProd (P.orbitIndices σ r) hr : P.Aut) * σ =
      σ * (P.orthogonalProd (P.orbitIndices σ r) hr : P.Aut) :=
  P.orthogonalProd_comm_aut _ _ σ fun _ hj ↦ indexEquiv_mem_orbitIndices_iff.mpr hj

/-- On a `σ`-fixed weight `x`, the product of reflections over a pairwise-orthogonal `σ`-orbit acts
by `x - P.coroot' r x • P.orbitSum σ r` (reflection in the orbit sum). -/
theorem orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule (σ : P.Aut) {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal)
    {x : M} (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    P.orthogonalProd (P.orbitIndices σ r) hr • x = x - P.coroot' r x • P.orbitSum σ r := by
  rw [orthogonalProd_smul, orbitSum_def, Finset.smul_sum]
  exact congrArg (x - ·)
    (Finset.sum_congr rfl fun j hj ↦ by rw [coroot'_eq_of_mem_orbitIndices hj hx])

section SimpleOrbit

variable (b : P.Base) (σ : P.Aut)

/-- Pairwise orthogonality of simple orbits at the representative `i ∈ b.support` extends to every
pair of distinct elements of `P.orbitIndices σ i`. -/
theorem pairwise_isOrthogonal_orbitIndices_of_mem_support
    (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0)
    {i : ι} (hi : i ∈ b.support) :
    (P.orbitIndices σ i : Set ι).Pairwise P.IsOrthogonal :=
  P.pairwise_isOrthogonal_orbitIndices_of_pairing_eq_zero σ (horth i hi)

/-- **The commuting block reflection of a simple orbit** `P.orbitIndices σ i` (`i ∈ b.support`). -/
noncomputable def simpleOrbitWeyl
    (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0)
    {i : ι} (hi : i ∈ b.support) : P.weylGroup :=
  P.orthogonalProd (P.orbitIndices σ i)
    (P.pairwise_isOrthogonal_orbitIndices_of_mem_support b σ horth hi)

variable (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0)

theorem simpleOrbitWeyl_def {i : ι} (hi : i ∈ b.support) :
    P.simpleOrbitWeyl b σ horth hi = P.orthogonalProd (P.orbitIndices σ i)
      (P.pairwise_isOrthogonal_orbitIndices_of_mem_support b σ horth hi) := by rfl
theorem simpleOrbitWeyl_eq_of_mem {i j : ι} (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hmem : j ∈ P.orbitIndices σ i) :
    P.simpleOrbitWeyl b σ horth hj = P.simpleOrbitWeyl b σ horth hi := by
  rw [simpleOrbitWeyl_def, simpleOrbitWeyl_def, orthogonalProd_def, orthogonalProd_def]
  exact Finset.noncommProd_congr (orbitIndices_eq_of_mem hmem) (fun _ _ ↦ rfl) _
theorem simpleOrbitWeyl_smul {i : ι} (hi : i ∈ b.support) (x : M) :
    P.simpleOrbitWeyl b σ horth hi • x = x - ∑ j ∈ P.orbitIndices σ i, P.coroot' j x • P.root j :=
  P.orthogonalProd_smul _ _ x
@[simp] theorem simpleOrbitWeyl_mul_self {i : ι} (hi : i ∈ b.support) :
    P.simpleOrbitWeyl b σ horth hi * P.simpleOrbitWeyl b σ horth hi = 1 :=
  P.orthogonalProd_mul_self _ _
@[simp] theorem simpleOrbitWeyl_inv {i : ι} (hi : i ∈ b.support) :
    (P.simpleOrbitWeyl b σ horth hi)⁻¹ = P.simpleOrbitWeyl b σ horth hi :=
  P.orthogonalProd_inv _ _
theorem simpleOrbitWeyl_comm_aut {i : ι} (hi : i ∈ b.support) :
    (P.simpleOrbitWeyl b σ horth hi : P.Aut) * σ = σ * (P.simpleOrbitWeyl b σ horth hi : P.Aut) :=
  P.orthogonalProd_orbitIndices_comm_aut σ _

/-- On any `σ`-fixed weight `x`, `simpleOrbitWeyl` acts as `x - P.coroot' i x • P.orbitSum σ i`
(reflection in the simple-orbit sum). -/
theorem simpleOrbitWeyl_smul_of_mem_fixedSubmodule {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    P.simpleOrbitWeyl b σ horth hi • x = x - P.coroot' i x • P.orbitSum σ i :=
  P.orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule σ _ hx

end SimpleOrbit
end SingleOrbit

/-! ### Per-orbit coroot, reflection, and Cartan formulas on any realization -/

namespace OrbitSumRealization

section Pairwise

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] {b : P.Base} {σ : P.Aut} (F : P.OrbitSumRealization b σ)

/-- In any orbit-sum realization over a characteristic-zero domain, for any pairwise-orthogonal
orbit `P.orbitIndices σ r`, the folded coroot of `P.orbitSum σ r` is `(P.coroot' r)` restricted to
`LinearMap.fixedSubmodule σ.weightMap`. -/
theorem coroot_orbitSum_of_pairwise {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal) :
    F.pairing.coroot ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ =
      (P.coroot' r).comp (LinearMap.fixedSubmodule σ.weightMap).subtype :=
  F.coroot_eq_of_commute _ (P.orthogonalProd_orbitIndices_comm_aut σ hr)
    (by rw [LinearMap.comp_apply, Submodule.coe_subtype, F.coe_root]
        exact P.coroot'_orbitSum_self_of_pairwise σ hr)
    fun x ↦ P.orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule σ hr x.property

/-- In any orbit-sum realization over a characteristic-zero domain, for any pairwise-orthogonal
orbit `P.orbitIndices σ r`, evaluating the folded coroot of `P.orbitSum σ r` on `x` gives
`P.coroot' r x`. -/
theorem coroot_orbitSum_apply_of_pairwise {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ x =
      P.coroot' r (x : M) := by
  rw [F.coroot_orbitSum_of_pairwise hr, LinearMap.comp_apply, Submodule.coe_subtype]

/-- In any orbit-sum realization over a characteristic-zero domain, for any pairwise-orthogonal
orbit `P.orbitIndices σ r`, `F.pairing.coroot'` at `P.orbitSum σ r` acts as `P.coroot' r`. -/
theorem coroot'_orbitSum_of_pairwise {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ x =
      P.coroot' r (x : M) := by
  rw [F.coroot'_apply, F.coroot_orbitSum_apply_of_pairwise hr]

/-- In any orbit-sum realization over a characteristic-zero domain, for any pairwise-orthogonal
orbit `P.orbitIndices σ r`, the folded reflection in `P.orbitSum σ r` acts on fixed weights as
`P.orthogonalProd (P.orbitIndices σ r) hr`. -/
theorem coe_reflection_orbitSum_of_pairwise {r : ι}
    (hr : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.pairing.reflection ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ x : M) =
      P.orthogonalProd (P.orbitIndices σ r) hr • (x : M) := by
  rw [reflection_apply, Submodule.coe_sub, Submodule.coe_smul, F.coe_root,
    F.coroot'_orbitSum_of_pairwise hr x,
    P.orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule σ hr x.property]

/-- In any orbit-sum realization over a characteristic-zero domain, when `P.orbitIndices σ s` is
pairwise orthogonal, pairing `P.orbitSum σ r` with the folded coroot of `P.orbitSum σ s` equals
`∑ k ∈ P.orbitIndices σ r, P.pairing k s`. -/
theorem pairing_orbitSum_of_pairwise (r : ι) {s : ι}
    (hs : (P.orbitIndices σ s : Set ι).Pairwise P.IsOrthogonal) :
    F.pairing.pairing ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩
      ⟨P.orbitSum σ s, P.orbitSum_mem_foldedIndices σ s⟩ =
      ∑ k ∈ P.orbitIndices σ r, P.pairing k s := by
  rw [← root_coroot'_eq_pairing, F.coroot'_orbitSum_of_pairwise hs, F.root_orbitSum]
  simp only [orbitSum_def, map_sum, root_coroot'_eq_pairing]

/-- In any orbit-sum realization of a crystallographic root pairing over a characteristic-zero
domain, when `P.orbitIndices σ s` is pairwise orthogonal, the folded integer Cartan pairing of
`P.orbitSum σ r` with `P.orbitSum σ s` equals `∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k s`. -/
theorem pairingIn_orbitSum_of_pairwise [P.IsCrystallographic] (r : ι) {s : ι}
    (hs : (P.orbitIndices σ s : Set ι).Pairwise P.IsOrthogonal) :
    F.pairing.pairingIn ℤ ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩
      ⟨P.orbitSum σ s, P.orbitSum_mem_foldedIndices σ s⟩ =
      ∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k s :=
  FaithfulSMul.algebraMap_injective ℤ R <| by
    rw [algebraMap_pairingIn, F.pairing_orbitSum_of_pairwise r hs, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (P.algebraMap_pairingIn ℤ k s).symm

end Pairwise

/-- In any orbit-sum realization over a characteristic-zero field `K`, when `P.orbitIndices σ s` is
pairwise orthogonal, pairing `P.orbitSum σ r` with the folded coroot of `P.orbitSum σ s` equals the
double sum of `P.pairing k l` over both orbits divided by `#(P.orbitIndices σ s)`. -/
theorem pairing_orbitSum_eq_div_of_pairwise {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : RootPairing ι K M N} [Finite ι] {b : P.Base} {σ : P.Aut} (F : P.OrbitSumRealization b σ)
    (r : ι) {s : ι} (hs : (P.orbitIndices σ s : Set ι).Pairwise P.IsOrthogonal) :
    F.pairing.pairing ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩
      ⟨P.orbitSum σ s, P.orbitSum_mem_foldedIndices σ s⟩ =
      (∑ k ∈ P.orbitIndices σ r, ∑ l ∈ P.orbitIndices σ s, P.pairing k l) /
        (#(P.orbitIndices σ s) : K) := by
  have hcard : (#(P.orbitIndices σ s) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_orbitIndices_pos P σ s).ne'
  rw [F.pairing_orbitSum_of_pairwise r hs, eq_div_iff hcard, Finset.sum_comm]
  have hconst (l : ι) (hl : l ∈ P.orbitIndices σ s) :
      ∑ k ∈ P.orbitIndices σ r, P.pairing k l = ∑ k ∈ P.orbitIndices σ r, P.pairing k s := by
    simp only [← root_coroot'_eq_pairing, ← map_sum, ← orbitSum_def]
    exact coroot'_eq_of_mem_orbitIndices hl (P.orbitSum_mem_fixedSubmodule σ r)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

end OrbitSumRealization

/-! ### Simply laced pairing with orbit sums -/

section SimplyLacedOrbitForm

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
  (b : P.Base) (σ : P.Aut)

/-- Under `b.simplyLacedForm`, pairing a `σ`-fixed weight `x` with `P.orbitSum σ r` multiplies
`P.coroot' r x` by `#(P.orbitIndices σ r)`. -/
theorem simplyLacedForm_apply_orbitSum_of_mem_fixedSubmodule
    (hsl : b.cartanMatrix.IsSimplyLaced) {x : M} (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap)
    (r : ι) : (b.simplyLacedForm hsl).form x (P.orbitSum σ r) =
      (#(P.orbitIndices σ r) : R) * P.coroot' r x := by
  rw [orbitSum_def, map_sum, Finset.sum_congr rfl fun j hj ↦ by
    rw [b.simplyLacedForm_apply_root hsl, coroot'_eq_of_mem_orbitIndices hj hx],
    Finset.sum_const, nsmul_eq_mul]

/-- If the orbit of `r` is pairwise orthogonal, then `P.orbitSum σ r` has squared length
`2 * #(P.orbitIndices σ r)` under `b.simplyLacedForm`. -/
theorem simplyLacedForm_apply_orbitSum_self_of_pairwise (hsl : b.cartanMatrix.IsSimplyLaced)
    {r : ι} (hpair : (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal) :
    (b.simplyLacedForm hsl).form (P.orbitSum σ r) (P.orbitSum σ r) =
      2 * (#(P.orbitIndices σ r) : R) := by
  rw [P.simplyLacedForm_apply_orbitSum_of_mem_fixedSubmodule b σ hsl
    (P.orbitSum_mem_fixedSubmodule σ r) r, P.coroot'_orbitSum_self_of_pairwise σ hpair, mul_comm]

end SimplyLacedOrbitForm

/-! ### Height descent and Stembridge's Claim 4 -/

section Ordered

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
  (b : P.Base) (σ : P.Aut)

private theorem height_weylGroupToPerm_simpleOrbitWeyl (hsl : b.cartanMatrix.IsSimplyLaced)
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0)
    {i : ι} (hi : i ∈ b.support) (r : ι) :
    (b.height (P.weylGroupToPerm (P.simpleOrbitWeyl b σ horth hi) r) : K) =
      (b.height r : K) - (b.simplyLacedForm hsl).form (P.root r) (P.orbitSum σ i) := by
  calc (b.height (P.weylGroupToPerm (P.simpleOrbitWeyl b σ horth hi) r) : K)
      = heightLinearMap P b
          (P.root r - ∑ j ∈ P.orbitIndices σ i, P.coroot' j (P.root r) • P.root j) := by
        rw [← heightLinearMap_root P b, ← P.weylGroup_apply_root, simpleOrbitWeyl_smul]
    _ = (b.height r : K) - ∑ j ∈ P.orbitIndices σ i, P.coroot' j (P.root r) := by
        rw [map_sub, heightLinearMap_root, map_sum]
        refine congrArg ((b.height r : K) - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        rw [map_smul, heightLinearMap_simpleRoot P b ⟨j, b.orbitIndices_subset_support hσ hi hj⟩,
          smul_eq_mul, mul_one]
    _ = (b.height r : K) - (b.simplyLacedForm hsl).form (P.root r) (P.orbitSum σ i) := by
        rw [orbitSum_def, map_sum]
        exact congrArg ((b.height r : K) - ·)
          (Finset.sum_congr rfl fun j _ ↦ (b.simplyLacedForm_apply_root hsl _ _).symm)

private theorem exists_mem_support_pos_form_orbitSum_of_isPos (hsl : b.cartanMatrix.IsSimplyLaced)
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) {r : ι} (hr : b.IsPos r) :
    ∃ i ∈ b.support, 0 < (b.simplyLacedForm hsl).form (P.root r) (P.orbitSum σ i) := by
  set B := b.simplyLacedForm hsl
  have hu_pos := b.posDef_simplyLacedForm hsl (P.orbitSum σ r) (orbitSum_ne_zero hσ r)
  obtain ⟨c, hc⟩ := (mem_posRootCone P b).mp (orbitSum_mem_posRootCone hσ hr)
  obtain ⟨i, hi, hipos⟩ : ∃ i ∈ b.support, 0 < B.form (P.orbitSum σ r) (P.root i) := by
    by_contra! hle
    exact not_lt_of_ge (hc ▸ (map_sum (B.form (P.orbitSum σ r)) _ _).trans_le
      (Finset.sum_nonpos fun i hi ↦ by rw [map_nsmul]; exact nsmul_nonpos (hle i hi) (c i))) hu_pos
  have hprod := mul_pos (Nat.cast_pos.mpr (card_orbitIndices_pos P σ i)) hipos
  have hsymm (x y : M) : B.form x y = B.form y x := B.symm.eq x y
  have heq : (#(P.orbitIndices σ i) : K) * B.form (P.orbitSum σ r) (P.root i) =
      (#(P.orbitIndices σ r) : K) * B.form (P.root r) (P.orbitSum σ i) := by
    calc (#(P.orbitIndices σ i) : K) * B.form (P.orbitSum σ r) (P.root i)
        = B.form (P.orbitSum σ i) (P.orbitSum σ r) := by
          rw [b.simplyLacedForm_apply_root hsl,
            ← P.simplyLacedForm_apply_orbitSum_of_mem_fixedSubmodule b σ hsl
              (P.orbitSum_mem_fixedSubmodule σ r) i, hsymm]
      _ = (#(P.orbitIndices σ r) : K) * B.form (P.root r) (P.orbitSum σ i) := by
          rw [P.simplyLacedForm_apply_orbitSum_of_mem_fixedSubmodule b σ hsl
            (P.orbitSum_mem_fixedSubmodule σ i) r, ← b.simplyLacedForm_apply_root hsl,
            hsymm (P.orbitSum σ i) (P.root r)]
  exact ⟨i, hi, pos_of_mul_pos_right (heq ▸ hprod) (Nat.cast_nonneg _)⟩

section FoldHypotheses

variable (hsl : b.cartanMatrix.IsSimplyLaced) (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
  (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0)
include hsl hσ horth

/-- **Height descent to a simple orbit.** When `P` is a simply laced root system over a linearly
ordered field and `σ` permutes `b.support` with pairwise-orthogonal simple orbits, every
`b`-positive root `r` is the image of some `i ∈ b.support` under `w : P.weylGroup` commuting with
`σ`. -/
theorem exists_weylGroup_comm_and_mem_support_of_isPos {r : ι} (hr : b.IsPos r) :
    ∃ w : P.weylGroup, (w : P.Aut) * σ = σ * (w : P.Aut) ∧
      ∃ i ∈ b.support, P.weylGroupToPerm w i = r := by
  generalize hn : (b.height r).natAbs = n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    obtain ⟨i, hi, hpos⟩ := P.exists_mem_support_pos_form_orbitSum_of_isPos b σ hsl hσ hr
    by_cases hmem : r ∈ P.orbitIndices σ i
    · exact ⟨1, by simp, r, b.orbitIndices_subset_support hσ hi hmem, rfl⟩
    · let w_i := P.simpleOrbitWeyl b σ horth hi
      set r' := P.weylGroupToPerm w_i r
      have hr'_pos : b.IsPos r' := P.isPos_weylGroupToPerm_orthogonalProd
        (P.pairwise_isOrthogonal_orbitIndices_of_mem_support b σ horth hi)
        (b.orbitIndices_subset_support hσ hi) hr hmem
      have hlt_Z : b.height r' < b.height r := Int.cast_lt.mp <| by
        rw [P.height_weylGroupToPerm_simpleOrbitWeyl b σ hsl hσ horth hi r]; linarith
      have hr'_nonneg : 0 ≤ b.height r' := b.isPos_iff'.mp hr'_pos
      obtain ⟨w', hw'_comm, i₀, hi₀, hw'i₀⟩ := ih _ (by lia) hr'_pos rfl
      refine ⟨w_i * w', ?_, i₀, hi₀, ?_⟩
      · rw [Subgroup.coe_mul, mul_assoc, hw'_comm, ← mul_assoc,
          P.simpleOrbitWeyl_comm_aut b σ horth hi, mul_assoc]
      · rw [map_mul, Equiv.Perm.mul_apply, hw'i₀, ← Equiv.Perm.mul_apply, ← map_mul,
          P.simpleOrbitWeyl_mul_self b σ horth hi, map_one, Equiv.Perm.one_apply]

/-- **Height descent of a fixed root.** When `P` is a simply laced root system over a linearly
ordered field and `σ` permutes `b.support` with pairwise-orthogonal simple orbits, every
`b`-positive root `r` fixed by `σ` is the image of some `i ∈ b.support` fixed by `σ` under
`w : P.weylGroup` commuting with `σ`. -/
theorem exists_weylGroup_comm_and_mem_support_of_isPos_of_indexEquiv_eq {r : ι} (hr : b.IsPos r)
    (hfix : σ.indexEquiv r = r) :
    ∃ w : P.weylGroup, (w : P.Aut) * σ = σ * (w : P.Aut) ∧
      ∃ i ∈ b.support, σ.indexEquiv i = i ∧ P.weylGroupToPerm w i = r := by
  obtain ⟨w, hw, i, hi, rfl⟩ :=
    P.exists_weylGroup_comm_and_mem_support_of_isPos b σ hsl hσ horth hr
  refine ⟨w, hw, i, hi, ?_, rfl⟩
  -- `w` commutes with `σ` on the roots and is injective on them.
  have h : σ.indexEquiv (P.weylGroupToPerm w i) = P.weylGroupToPerm w (σ.indexEquiv i) :=
    Equiv.indexEquiv_comm_of_commute (Commute.symm hw) i
  exact ((P.weylGroupToPerm w).injective (hfix.symm.trans h)).symm

/-- **Fixed roots have fixed partners.** When `P` is a simply laced root system over a linearly
ordered field and `σ` permutes `b.support` with pairwise-orthogonal simple orbits, if every
`i ∈ b.support` fixed by `σ` has pairing `-1` with some root fixed by `σ`, then every root fixed
by `σ` has pairing `-1` with some root fixed by `σ`. -/
theorem exists_indexEquiv_eq_and_pairing_eq_neg_one
    (hnode : ∀ i ∈ b.support, σ.indexEquiv i = i → ∃ j, σ.indexEquiv j = j ∧ P.pairing i j = -1)
    {r : ι} (hr : σ.indexEquiv r = r) : ∃ j, σ.indexEquiv j = j ∧ P.pairing r j = -1 := by
  have hpos_case {s : ι} (hs : b.IsPos s) (hfix : σ.indexEquiv s = s) :
      ∃ j, σ.indexEquiv j = j ∧ P.pairing s j = -1 := by
    obtain ⟨w, hw, i, hi, hfixi, rfl⟩ :=
      P.exists_weylGroup_comm_and_mem_support_of_isPos_of_indexEquiv_eq b σ hsl hσ horth hs hfix
    obtain ⟨j, hj, hpair⟩ := hnode i hi hfixi
    -- `w` commutes with `σ` on the roots and preserves the pairing.
    refine ⟨P.weylGroupToPerm w j, ?_, (w : P.Aut).toHom.pairing.trans hpair⟩
    exact (Equiv.indexEquiv_comm_of_commute (Commute.symm hw) j).trans
      (congrArg (P.weylGroupToPerm w) hj)
  rcases Base.IsPos.or_neg b r with hpos | hneg
  · exact hpos_case hpos hr
  · -- The opposite root is positive and fixed, and the opposite of its partner is a partner.
    rw [indexNeg_neg] at hneg
    obtain ⟨j, hj, h⟩ := hpos_case hneg (indexEquiv_reflectionPerm_eq_self hr hr)
    refine ⟨P.reflectionPerm j j, indexEquiv_reflectionPerm_eq_self hj hj, ?_⟩
    rw [pairing_reflectionPerm_self_left] at h
    rw [pairing_reflectionPerm_self_right, h]

/-- **Stembridge's Claim 4.** When `P` is a simply laced root system over a linearly ordered field
and `σ` permutes `b.support` with pairwise-orthogonal simple orbits, **every** `σ`-orbit
`P.orbitIndices σ r` is pairwise orthogonal. -/
theorem pairwise_isOrthogonal_orbitIndices (r : ι) :
    (P.orbitIndices σ r : Set ι).Pairwise P.IsOrthogonal := by
  have hpos_case {s : ι} (hs : b.IsPos s) :
      (P.orbitIndices σ s : Set ι).Pairwise P.IsOrthogonal := by
    obtain ⟨w, hw_comm, i, hi, hwi⟩ :=
      P.exists_weylGroup_comm_and_mem_support_of_isPos b σ hsl hσ horth hs
    -- `hw_comm` is a `Commute`: `Commute a b` unfolds to `a * b = b * a` by definition
    have hwinv_comm (z : ι) := P.weylGroup.coe_inv w ▸
      Equiv.indexEquiv_comm_of_commute (Commute.inv_left hw_comm) z
    have hws : ((w⁻¹ : P.weylGroup) : P.Aut).indexEquiv s = i := by
      rw [← weylGroupToPerm_apply, ← hwi, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Equiv.Perm.one_apply]
    have himg {k : ι} (hk : k ∈ P.orbitIndices σ s) :
        ((w⁻¹ : P.weylGroup) : P.Aut).indexEquiv k ∈ P.orbitIndices σ i :=
      hws ▸ map_orbitIndices ((w⁻¹ : P.weylGroup) : P.Aut) hwinv_comm s ▸ Finset.mem_map_of_mem _ hk
    intro j hj k hk hjk
    have horth_i := P.pairwise_isOrthogonal_orbitIndices_of_mem_support b σ horth hi
      (himg hj) (himg hk) (((w⁻¹ : P.weylGroup) : P.Aut).indexEquiv.injective.ne hjk)
    exact ⟨(((w⁻¹ : P.weylGroup) : P.Aut).toHom.pairing (i := j) (j := k)).symm.trans horth_i.1,
      (((w⁻¹ : P.weylGroup) : P.Aut).toHom.pairing (i := k) (j := j)).symm.trans horth_i.2⟩
  by_cases hr : b.IsPos r
  · exact hpos_case hr
  · have hr_neg : b.IsPos (P.reflectionPerm r r) :=
      (isPos_reflectionPerm_self_iff_mem_negRoots P b r).mpr ((mem_negRoots P b r).mpr hr)
    have hneg_orb := hpos_case hr_neg
    intro j hj k hk hjk
    have hne : P.reflectionPerm j j ≠ P.reflectionPerm k k := fun h ↦ hjk <| by
      rw [← P.reflectionPerm_reflectionPerm_self j, h, P.reflectionPerm_reflectionPerm_self]
    have horth_neg := hneg_orb (reflectionPerm_self_mem_orbitIndices hj)
      (reflectionPerm_self_mem_orbitIndices hk) hne
    have hp (x y : ι) :
        P.pairing (P.reflectionPerm x x) (P.reflectionPerm y y) = P.pairing x y := by
      rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, neg_neg]
    exact ⟨(hp j k).symm.trans horth_neg.1, (hp k j).symm.trans horth_neg.2⟩

/-- When `P` is a simply laced root system over a linearly ordered field and `σ` permutes
`b.support` with pairwise-orthogonal simple orbits, distinct roots in any `σ`-orbit have zero Cartan
pairing. -/
theorem pairing_eq_zero_of_mem_orbitIndices {r j k : ι} (hj : j ∈ P.orbitIndices σ r)
    (hk : k ∈ P.orbitIndices σ r) (hjk : j ≠ k) : P.pairing j k = 0 :=
  (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r hj hk hjk).1

/-- When `P` is a simply laced root system over a linearly ordered field and `σ` permutes
`b.support` with pairwise-orthogonal simple orbits, distinct roots in any `σ`-orbit have zero
integer Cartan pairing. -/
theorem pairingIn_eq_zero_of_mem_orbitIndices {r j k : ι} (hj : j ∈ P.orbitIndices σ r)
    (hk : k ∈ P.orbitIndices σ r) (hjk : j ≠ k) : P.pairingIn ℤ j k = 0 :=
  FaithfulSMul.algebraMap_injective ℤ K <| by
    rw [algebraMap_pairingIn, map_zero]
    exact P.pairing_eq_zero_of_mem_orbitIndices b σ hsl hσ horth hj hk hjk

/-- **Squared length of every orbit sum.** When `P` is a simply laced root system over a linearly
ordered field and `σ` permutes `b.support` with pairwise-orthogonal simple orbits,
`P.orbitSum σ r` has squared length `2 * #(P.orbitIndices σ r)` under `b.simplyLacedForm`. -/
theorem simplyLacedForm_apply_orbitSum_self (r : ι) :
    (b.simplyLacedForm hsl).form (P.orbitSum σ r) (P.orbitSum σ r) =
      2 * (#(P.orbitIndices σ r) : K) :=
  P.simplyLacedForm_apply_orbitSum_self_of_pairwise b σ hsl
    (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r)

/-- **The commuting block reflection of an arbitrary root orbit**, when `P` is a simply laced root
system over a linearly ordered field and `σ` permutes `b.support` with pairwise-orthogonal simple
orbits. -/
noncomputable def orbitWeyl (r : ι) : P.weylGroup :=
  P.orthogonalProd (P.orbitIndices σ r) (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r)

theorem orbitWeyl_def (r : ι) : P.orbitWeyl b σ hsl hσ horth r =
    P.orthogonalProd (P.orbitIndices σ r)
      (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r) := by rfl
theorem orbitWeyl_eq_of_mem {r j : ι} (hj : j ∈ P.orbitIndices σ r) :
    P.orbitWeyl b σ hsl hσ horth j = P.orbitWeyl b σ hsl hσ horth r := by
  rw [orbitWeyl_def, orbitWeyl_def, orthogonalProd_def, orthogonalProd_def]
  exact Finset.noncommProd_congr (orbitIndices_eq_of_mem hj) (fun _ _ ↦ rfl) _
@[simp] theorem orbitWeyl_indexEquiv (r : ι) :
    P.orbitWeyl b σ hsl hσ horth (σ.indexEquiv r) = P.orbitWeyl b σ hsl hσ horth r :=
  P.orbitWeyl_eq_of_mem b σ hsl hσ horth
    (indexEquiv_mem_orbitIndices_iff.mpr (self_mem_orbitIndices P σ r))
theorem orbitWeyl_eq_simpleOrbitWeyl {i : ι} (hi : i ∈ b.support) :
    P.orbitWeyl b σ hsl hσ horth i = P.simpleOrbitWeyl b σ horth hi := by rfl
theorem orbitWeyl_smul (r : ι) (x : M) :
    P.orbitWeyl b σ hsl hσ horth r • x = x - ∑ j ∈ P.orbitIndices σ r, P.coroot' j x • P.root j :=
  P.orthogonalProd_smul _ _ x
@[simp] theorem orbitWeyl_mul_self (r : ι) :
    P.orbitWeyl b σ hsl hσ horth r * P.orbitWeyl b σ hsl hσ horth r = 1 :=
  P.orthogonalProd_mul_self _ _
@[simp] theorem orbitWeyl_inv (r : ι) :
    (P.orbitWeyl b σ hsl hσ horth r)⁻¹ = P.orbitWeyl b σ hsl hσ horth r :=
  P.orthogonalProd_inv _ _
theorem orbitWeyl_comm_aut (r : ι) :
    (P.orbitWeyl b σ hsl hσ horth r : P.Aut) * σ = σ * (P.orbitWeyl b σ hsl hσ horth r : P.Aut) :=
  P.orthogonalProd_orbitIndices_comm_aut σ _

/-- On any `σ`-fixed weight `x`, `orbitWeyl` acts as `x - P.coroot' r x • P.orbitSum σ r`
(reflection in the orbit sum). -/
theorem orbitWeyl_smul_of_mem_fixedSubmodule (r : ι) {x : M}
    (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    P.orbitWeyl b σ hsl hσ horth r • x = x - P.coroot' r x • P.orbitSum σ r :=
  P.orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule σ _ hx

end FoldHypotheses

/-! ### Global coroot, reflection, and Cartan formulas on an orthogonal simply laced fold -/

namespace OrbitSumRealization

variable {P b σ} (F : P.OrbitSumRealization b σ)
  (hsl : b.cartanMatrix.IsSimplyLaced) (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
  (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0)
include hsl hσ horth

/-- In any orbit-sum realization of an orthogonal simply laced fold over a linearly ordered field,
the folded coroot of `P.orbitSum σ r` is `(P.coroot' r)` restricted to
`LinearMap.fixedSubmodule σ.weightMap`. -/
theorem coroot_orbitSum (r : ι) :
    F.pairing.coroot ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ =
      (P.coroot' r).comp (LinearMap.fixedSubmodule σ.weightMap).subtype :=
  F.coroot_orbitSum_of_pairwise (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r)

/-- In any orbit-sum realization of an orthogonal simply laced fold over a linearly ordered field,
evaluating the folded coroot of `P.orbitSum σ r` on a fixed weight `x` gives `P.coroot' r x`. -/
theorem coroot_orbitSum_apply (r : ι) (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ x = P.coroot' r (x : M) :=
  F.coroot_orbitSum_apply_of_pairwise (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r) x

/-- In any orbit-sum realization of an orthogonal simply laced fold over a linearly ordered field,
`F.pairing.coroot'` at `P.orbitSum σ r` acts on fixed weights as `P.coroot' r`. -/
theorem coroot'_orbitSum (r : ι) (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ x = P.coroot' r (x : M) :=
  F.coroot'_orbitSum_of_pairwise (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r) x

/-- In any orbit-sum realization of an orthogonal simply laced fold over a linearly ordered field,
the folded reflection in `P.orbitSum σ r` acts on `LinearMap.fixedSubmodule σ.weightMap` as
`P.orbitWeyl b σ hsl hσ horth r`. -/
theorem coe_reflection_orbitSum (r : ι) (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.pairing.reflection ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩ x : M) =
      P.orbitWeyl b σ hsl hσ horth r • (x : M) := by
  rw [F.coe_reflection_orbitSum_of_pairwise
    (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth r) x, orbitWeyl_def]

/-- **Folded Cartan pairing formula.** In any orbit-sum realization of an orthogonal simply laced
fold over a linearly ordered field, pairing `P.orbitSum σ r` with the folded coroot of
`P.orbitSum σ s` sums `P.pairing k s` over `k ∈ P.orbitIndices σ r`. -/
theorem pairing_orbitSum (r s : ι) :
    F.pairing.pairing ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩
      ⟨P.orbitSum σ s, P.orbitSum_mem_foldedIndices σ s⟩ =
      ∑ k ∈ P.orbitIndices σ r, P.pairing k s :=
  F.pairing_orbitSum_of_pairwise r (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth s)

/-- **Folded integer Cartan pairing formula.** In any orbit-sum realization of an orthogonal simply
laced fold over a linearly ordered field, the folded integer Cartan pairing of `P.orbitSum σ r` with
`P.orbitSum σ s` equals `∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k s`. -/
theorem pairingIn_orbitSum (r s : ι) :
    F.pairing.pairingIn ℤ ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩
      ⟨P.orbitSum σ s, P.orbitSum_mem_foldedIndices σ s⟩ =
      ∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k s :=
  F.pairingIn_orbitSum_of_pairwise r (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth s)

/-- **Stembridge's oriented Cartan formula (equation (3)).** In any orbit-sum realization of an
orthogonal simply laced fold over a linearly ordered field, pairing `P.orbitSum σ r` with the folded
coroot of `P.orbitSum σ s` equals the double sum of `P.pairing k l` over both orbits divided by
`#(P.orbitIndices σ s)`. -/
theorem pairing_orbitSum_eq_div (r s : ι) :
    F.pairing.pairing ⟨P.orbitSum σ r, P.orbitSum_mem_foldedIndices σ r⟩
      ⟨P.orbitSum σ s, P.orbitSum_mem_foldedIndices σ s⟩ =
      (∑ k ∈ P.orbitIndices σ r, ∑ l ∈ P.orbitIndices σ s, P.pairing k l) /
        (#(P.orbitIndices σ s) : K) :=
  F.pairing_orbitSum_eq_div_of_pairwise r (P.pairwise_isOrthogonal_orbitIndices b σ hsl hσ horth s)

end OrbitSumRealization

end Ordered

end RootPairing
