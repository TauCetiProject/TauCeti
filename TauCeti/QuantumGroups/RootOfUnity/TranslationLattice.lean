/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The lattice `M_ℓ` as the radical of a pairing at a root of unity

Let `P` be a reduced crystallographic root pairing over a domain of characteristic zero, such as a
root datum over `ℤ`, with base `b`, a symmetrizer `d` and a level `ℓ`, and let
`ℓ_β = ℓ / gcd(ℓ, d_β)`. The lattice `M_ℓ` spanned by the `ℓ_β β` (`RootPairing.levelLattice`) is,
for a pairing over a field, the coroot lattice of the level-`ℓ` pairing
(`RootPairing.toAddSubgroup_corootSpan_levelPairing`), so the lattice of translations of the
level-`ℓ` affine Weyl group (`RootPairing.constVAdd_mem_affineWeylGroup_levelPairing_iff`). It is
spanned by the `ℓ_i α_i` for the simple roots `α_i`
(`RootPairing.IsSymmetrizer.levelLattice_eq_closure_support`).

Let `u` have order `ℓ`, where `ℓ = 0` means that the order is infinite; for a quantum group at `q`,
`u = q²`. Consider a pairing `B` of `M` with a monoid `G` of evaluation points (associativity is not
used), with `B(α_i, g) = u ^ (d_i y_i(g))` for integers `y_i(g)`. The example is
`B(x, ν) = q ^ (2 (x, ν))` for weights `ν`, where `y_i(ν) = ⟨ν, α_i^∨⟩`. The number `2 (x, ν)` can
be a fraction, with a denominator `e` that does not depend on `x` and `ν`, so this `B` is defined
after the choice of an `e`-th root of `q`. Suppose that for each `i` there is a point `g` such that
`y_i(g)` is prime to `ℓ_i` and `ℓ_j` divides `y_j(g)` for `j ≠ i`; for weights `ν` this holds when
the fundamental weights are among the points. Then an element of the root lattice pairs trivially
with every point exactly when it lies in `M_ℓ`
(`RootPairing.IsSymmetrizer.map₂_ofAdd_eq_one_iff_mem_levelLattice`).

So the evaluations `e^x ↦ r(x) B(x, g)` detect whether an element of the group algebra supported on
one coset of the root lattice vanishes modulo `M_ℓ`
(`RootPairing.IsSymmetrizer.mapDomain_mk_levelLattice_eq_zero_iff`). Here `r` is a character with
`r(α_i) = u ^ (d_i m_i)` for integers `m_i`. For `m = 0` it can be trivial, and for `m = 1` an
example is `r(x) = q ^ ((2ρ, x))`, for which the evaluation at `ν` is `e^x ↦ q ^ (2 (x, ν + ρ))`.
This is one ingredient of the step of Sawin's proof of the quantum Racah formula that separates the
weights of the level-`ℓ` alcove. That step also uses the alternation under the level-`ℓ` affine Weyl
group, which is not treated here.

## The condition on the points cannot be dropped

For `PGL₂` the weight lattice is `ℤ α`, with `⟨α, α^∨⟩ = 2`. Take `ℓ = 4`, so that `q² = i` is a
primitive fourth root of unity, and take only weights of `PGL₂` as points. Then
`B(2α, nα) = i ^ (4n)` is `1` for every `n`, but `2α` is not in `M_4 = 4ℤα`. The weights of the
alcove are `0` and `α`, and the characters `1` and `e^α + 1 + e^(-α)` agree at both: the value of
`e^α` is `i` at the point `0` and `-i` at the point `α`. The condition fails because
`⟨nα, α^∨⟩ = 2n` is never prime to `ℓ_α = 4`. The weights of `SL₂` include the fundamental weight
`α/2`, and there `2α` pairs to `-1`. The points need not include the fundamental weights: for odd
`ℓ` the weights of `PGL₂` satisfy the condition, with `α` as the point. The levels `ℓ_i` cannot be
replaced by `ℓ` without loss: for `PSp₆` and `ℓ = 10` the simple roots `α_1`, `α_2` have level `10`
and the long simple root `α_3` has level `5`. The integers `y_i` of a weight are those with
`y_1 + y_3` even, and `(1, 0, 5)`, `(0, 1, 0)` and `(0, 0, 2)` satisfy the condition. No weight has
`y_1` prime to `10` and `y_3` divisible by `10`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §3 and §5.
-/

public section

open TauCeti Set Multiplicative

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (d : ι → ℕ) (ℓ : ℕ)

/-- **The lattice `M_ℓ`** spanned by the multiples `ℓ_β β` of the roots. -/
def levelLattice : AddSubgroup M :=
  AddSubgroup.closure (range fun i ↦ rootLevel d ℓ i • P.root i)

/-- The defining formula of `RootPairing.levelLattice`. -/
theorem levelLattice_def :
    P.levelLattice d ℓ = AddSubgroup.closure (range fun i ↦ rootLevel d ℓ i • P.root i) := (rfl)

theorem rootLevel_smul_root_mem_levelLattice (i : ι) :
    rootLevel d ℓ i • P.root i ∈ P.levelLattice d ℓ :=
  AddSubgroup.subset_closure (mem_range_self i)

/-- The lattice `M_ℓ` is contained in the root lattice. -/
theorem levelLattice_le_rootSpan : P.levelLattice d ℓ ≤ (P.rootSpan ℤ).toAddSubgroup := by
  rw [levelLattice_def, AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact nsmul_mem (Submodule.subset_span (mem_range_self i) : P.root i ∈ P.rootSpan ℤ) _

variable {d ℓ} in
/-- The lattice `M_ℓ` is stable under each reflection that preserves the levels. For a symmetrizer
`d` every reflection does (`RootPairing.IsSymmetrizer.rootLevel_reflectionPerm`). -/
theorem reflection_mem_levelLattice {i : ι}
    (hl : ∀ j, rootLevel d ℓ (P.reflectionPerm i j) = rootLevel d ℓ j) {x : M}
    (hx : x ∈ P.levelLattice d ℓ) : P.reflection i x ∈ P.levelLattice d ℓ := by
  rw [levelLattice_def] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    dsimp only
    rw [map_nsmul, ← root_reflectionPerm, ← hl j]
    exact P.rootLevel_smul_root_mem_levelLattice d ℓ _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- For a root pairing over a field, `M_ℓ` is the coroot lattice of the level-`ℓ` pairing. -/
theorem toAddSubgroup_corootSpan_levelPairing {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N)
    [P.IsCrystallographic] [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ] :
    ((P.levelPairing hd ℓ).corootSpan ℤ).toAddSubgroup = P.levelLattice d ℓ := by
  simp only [corootSpan_levelPairing_int, Submodule.span_int_eq_addSubgroupClosure,
    levelLattice_def, Nat.cast_smul_eq_nsmul]

namespace IsSymmetrizer

variable [CharZero R] {P d ℓ} [P.IsCrystallographic] (hd : P.IsSymmetrizer d)
include hd

/-- **The lattice `M_ℓ` of a symmetrizer is stable under the Weyl group.** -/
theorem smul_mem_levelLattice (w : P.weylGroup) (x : M) (hx : x ∈ P.levelLattice d ℓ) :
    w • x ∈ P.levelLattice d ℓ :=
  (weylGroup.smul_mem_iff_of_forall_mapsTo (S := P.levelLattice d ℓ)
    (fun i _ ↦ P.reflection_mem_levelLattice (hd.rootLevel_reflectionPerm ℓ i)) w).mpr hx

/-- **The lattice `M_ℓ` is spanned by the multiples `ℓ_i α_i` of the simple roots.** -/
theorem levelLattice_eq_closure_support [Finite ι] [IsDomain R] [P.IsReduced]
    (b : P.Base) : P.levelLattice d ℓ =
      AddSubgroup.closure ((fun i ↦ rootLevel d ℓ i • P.root i) '' b.support) := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_)
    (AddSubgroup.closure_mono (image_subset_range _ _))
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hrefl (i j : ι) : rootLevel d ℓ (P.reflectionPerm j i) • P.root (P.reflectionPerm j i) =
      rootLevel d ℓ i • P.root i - (rootLevel d ℓ i * P.pairingIn ℤ i j) • P.root j := by
    rw [hd.rootLevel_reflectionPerm, root_reflectionPerm, reflection_apply, smul_sub,
      root_coroot'_eq_pairing, mul_smul, natCast_zsmul, ← P.algebraMap_pairingIn ℤ,
      algebraMap_smul]
  induction i using b.induction_reflect with
  | h₀ i hi =>
    rw [SetLike.mem_coe, hrefl, pairingIn_same, mul_comm _ (2 : ℤ), mul_smul, natCast_zsmul]
    exact sub_mem hi (zsmul_mem hi 2)
  | h₁ i hi => exact AddSubgroup.subset_closure (mem_image_of_mem _ hi)
  | h₂ i j hi hj =>
    obtain ⟨k, hk⟩ := hd.rootLevel_dvd_rootLevel_mul_pairingIn ℓ i j
    rw [SetLike.mem_coe, hrefl, hk, mul_comm _ k, mul_smul, natCast_zsmul]
    exact sub_mem hi (zsmul_mem (AddSubgroup.subset_closure (mem_image_of_mem _ hj)) k)

section Radical

variable [Finite ι] [IsDomain R] [P.IsReduced] {b : P.Base}

/-- If `u ^ ℓ = 1`, a character with values `u ^ (d_i m_i)` at the simple roots is trivial on
`M_ℓ`. -/
theorem map_ofAdd_eq_one_of_mem_levelLattice {H : Type*} [Group H] {u : H} (hu : u ^ ℓ = 1)
    {χ : Multiplicative M →* H} {m : ι → ℤ}
    (hχ : ∀ i ∈ b.support, χ (ofAdd (P.root i)) = u ^ (d i * m i)) {x : M}
    (hx : x ∈ P.levelLattice d ℓ) : χ (ofAdd x) = 1 := by
  rw [hd.levelLattice_eq_closure_support b] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    dsimp only
    obtain ⟨k, hk⟩ := (natCast_rootLevel_dvd_iff_of_ne_zero (ℓ := ℓ) (hd.pos i).ne' _).mp dvd_rfl
    have h : (d i * m i : ℤ) * rootLevel d ℓ i = ℓ * (m i * k) := by linear_combination m i * hk
    rw [ofAdd_nsmul, map_pow, hχ i hi, ← zpow_natCast, ← zpow_mul, h, zpow_mul, zpow_natCast, hu,
      one_zpow]
  | zero => rw [ofAdd_zero, map_one]
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, mul_one]
  | neg x _ hx => rw [ofAdd_neg, map_inv, hx, inv_one]

variable {G H : Type*} [MulOneClass G] [CommGroup H] {u : H} {B : Multiplicative M →* G →* H}
  {y : G → ι → ℤ}
  (hB : ∀ i ∈ b.support, ∀ g, B (ofAdd (P.root i)) g = u ^ (d i * y g i))
include hB

/-- If `u ^ ℓ = 1`, an element of `M_ℓ` pairs trivially with every point. -/
theorem map₂_ofAdd_eq_one_of_mem_levelLattice (hu : u ^ ℓ = 1) {x : M}
    (hx : x ∈ P.levelLattice d ℓ) :
    B (ofAdd x) = 1 :=
  MonoidHom.ext fun g ↦ hd.map_ofAdd_eq_one_of_mem_levelLattice (b := b) hu
    (χ := (MonoidHom.eval g).comp B) (m := y g) (fun i hi ↦ hB i hi g) hx

variable (hy : ∀ i ∈ b.support, ∃ g, IsCoprime (y g i) (rootLevel d ℓ i : ℤ) ∧
  ∀ j ∈ b.support, j ≠ i → (rootLevel d ℓ j : ℤ) ∣ y g j)
include hy

/-- **The radical of the pairing on the root lattice is `M_ℓ`**, if `u` has order `ℓ` and for each
simple root `α_i` there is a point `g` such that `y_i(g)` is prime to `ℓ_i` and `ℓ_j` divides
`y_j(g)` for the other simple roots `α_j`. -/
theorem map₂_ofAdd_eq_one_iff_mem_levelLattice (hu : orderOf u = ℓ) {x : M}
    (hx : x ∈ P.rootSpan ℤ) :
    B (ofAdd x) = 1 ↔ x ∈ P.levelLattice d ℓ := by
  refine ⟨fun h ↦ ?_, hd.map₂_ofAdd_eq_one_of_mem_levelLattice hB (hu ▸ pow_orderOf_eq_one u)⟩
  rw [rootSpan, ← b.span_int_root_support, Submodule.mem_span_image_finset_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨g, hgi, hgj⟩ := hy i i.property
  -- At this point the pairing is `u ^ (d_i c_i y_i)`, so `ℓ_i` divides `c_i y_i`, hence `c_i`.
  have h1 : (ℓ : ℤ) ∣ ∑ j, c j * (d j * y g j) := by
    rw [← hu, orderOf_dvd_iff_zpow_eq_one, ← Finset.prod_zpow_eq_zpow_sum]
    have h2 := DFunLike.congr_fun h g
    rw [ofAdd_sum, map_prod, prod_apply, one_apply] at h2
    rw [← h2]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [ofAdd_zsmul, map_zpow, pow_apply, hB j j.property, ← zpow_mul, mul_comm (c j)]
  have h3 : (ℓ : ℤ) ∣ d i * (c i * y g i) := by
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : (ℓ : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, c j * (d j * y g j) :=
      Finset.dvd_sum fun j hj ↦ ((natCast_rootLevel_dvd_iff_of_ne_zero (hd.pos j).ne' _).mp
        (hgj j j.property fun h ↦ Finset.ne_of_mem_erase hj (Subtype.ext h))).mul_left _
    rw [mul_left_comm (d i : ℤ) (c i)]
    exact (dvd_add_left h2).mp h1
  obtain ⟨k, hk⟩ := hgi.symm.dvd_of_dvd_mul_right
    ((natCast_rootLevel_dvd_iff_of_ne_zero (hd.pos i).ne' _).mpr h3)
  rw [hk, mul_comm _ k, mul_smul, natCast_zsmul]
  exact zsmul_mem (P.rootLevel_smul_root_mem_levelLattice d ℓ i) k

end Radical

/-- **The evaluations at a root of unity separate the classes modulo `M_ℓ`.** Let `k` embed in the
domain `S`, let `u : Sˣ` have order `ℓ`, and let `B(α_i, g) = u ^ (d_i y_i(g))` and
`r(α_i) = u ^ (d_i m_i)` for integers `y_i(g)` and `m_i`. For each simple root `α_i` let there be a
point `g` such that `y_i(g)` is prime to `ℓ_i` and `ℓ_j` divides `y_j(g)` for the other simple roots
`α_j`. An element `f` of `k[M]` supported on one coset of the root lattice has image `0` in
`k[M ⧸ M_ℓ]` exactly when all the evaluations `e^x ↦ r(x) B(x, g)` vanish on `f`. -/
theorem mapDomain_mk_levelLattice_eq_zero_iff [Finite ι] [IsDomain R] [P.IsReduced]
    {b : P.Base} {k S G : Type*} [CommSemiring k] [CommRing S] [IsDomain S] [Algebra k S]
    [FaithfulSMul k S] [MulOneClass G] {u : Sˣ} (hu : orderOf u = ℓ)
    {B : Multiplicative M →* G →* Sˣ} {y : G → ι → ℤ}
    (hB : ∀ i ∈ b.support, ∀ g, B (ofAdd (P.root i)) g = u ^ (d i * y g i))
    (hy : ∀ i ∈ b.support, ∃ g, IsCoprime (y g i) (rootLevel d ℓ i : ℤ) ∧
      ∀ j ∈ b.support, j ≠ i → (rootLevel d ℓ j : ℤ) ∣ y g j)
    {r : Multiplicative M →* Sˣ} {m : ι → ℤ}
    (hr : ∀ i ∈ b.support, r (ofAdd (P.root i)) = u ^ (d i * m i))
    {f : AddMonoidAlgebra k M}
    (hf : ∀ x ∈ f.coeff.support, ∀ x' ∈ f.coeff.support, x - x' ∈ P.rootSpan ℤ) :
    AddMonoidAlgebra.mapDomain (QuotientAddGroup.mk' (P.levelLattice d ℓ)) f = 0 ↔
      ∀ g, AddMonoidAlgebra.lift k S M (B.pairingChar r g) f = 0 :=
  have hu' : u ^ ℓ = 1 := hu ▸ pow_orderOf_eq_one u
  AddMonoidAlgebra.mapDomain_mk_eq_zero_iff_forall_lift_pairingChar
    (fun _ ht ↦ hd.map₂_ofAdd_eq_one_of_mem_levelLattice hB hu' ht)
    (fun _ ht ↦ hd.map_ofAdd_eq_one_of_mem_levelLattice (b := b) hu' hr ht)
    fun x hx x' hx' h ↦
      (hd.map₂_ofAdd_eq_one_iff_mem_levelLattice hB hy hu (hf x hx x' hx')).mp h

end IsSymmetrizer

end RootPairing
