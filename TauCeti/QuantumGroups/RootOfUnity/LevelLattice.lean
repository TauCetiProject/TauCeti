/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PairingEvaluation
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.BigOperators.ZPow

/-!
# The lattice `M_ℓ` as the radical of a pairing at a root of unity

Let `P` be a root datum with base `b`, weight lattice `M`, a symmetrizer `d` and a level `ℓ > 0`,
and let `ℓ_β = ℓ / gcd(ℓ, d_β)`. The lattice `M_ℓ` spanned by the `ℓ_β β`
(`RootPairing.levelLattice`) is the lattice of translations of the level-`ℓ` affine Weyl group. It
is spanned by the `ℓ_i α_i` for the simple roots `α_i`
(`RootPairing.IsSymmetrizer.levelLattice_eq_closure_support`).

Let `u` have order `ℓ`; for a quantum group at `q`, `u = q²`. Consider a pairing `B` of `M` with a
monoid `G` of evaluation points, with `B(α_i, g) = u ^ (d_i y_i(g))` for integers `y_i(g)`. The
example is `B(x, ν) = q ^ (2 (x, ν))` for weights `ν`, where `y_i(ν) = ⟨ν, α_i^∨⟩`. The number
`2 (x, ν)` can be a fraction, with a denominator `e` that does not depend on `x` and `ν`, so this
`B` is defined after the choice of an `e`-th root of `q`. Suppose that for each `i` there is a point
`g` with `y_j(g) ≡ δ_ij` modulo `ℓ`; for weights `ν` this holds when the fundamental weights are
among the points. Then an element of the root lattice pairs trivially with every point exactly when
it lies in `M_ℓ` (`RootPairing.IsSymmetrizer.pairing_eq_one_iff_mem_levelLattice`).

So the evaluations `e^x ↦ r(x) B(x, g)` detect whether an element of the group algebra supported on
one coset of the root lattice vanishes modulo `M_ℓ`
(`RootPairing.IsSymmetrizer.mapDomain_mk_levelLattice_eq_zero_iff`). Here `r` is a character with
`r(α_i) = u ^ d_i`, such as `r(x) = q ^ ((2ρ, x))`, for which the evaluation at `ν` is
`e^x ↦ q ^ (2 (x, ν + ρ))`. This is the step of Sawin's proof of the quantum Racah formula that
separates the weights of the level-`ℓ` alcove.

## Why the points must contain the fundamental weights

For `PGL₂` the weight lattice is `ℤ α`, with `⟨α, α^∨⟩ = 2`. Take `ℓ = 4`, so that `q² = i` is a
primitive fourth root of unity, and take only weights of `PGL₂` as points. Then
`B(2α, nα) = i ^ (4n)` is `1` for every `n`, but `2α` is not in `M_4 = 4ℤα`. The weights of the
alcove are `0` and `α`, and the characters `1` and `e^α + 1 + e^(-α)` agree at both: the value of
`e^α` is `i` at the point `0` and `-i` at the point `α`. The weights of `SL₂` include the
fundamental weight `α/2`, and there `2α` pairs to `-1`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §3 and §5.
-/

public section

open TauCeti Set Multiplicative

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (d : ι → ℕ)
  (ℓ : ℕ)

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

namespace IsSymmetrizer

variable {P d ℓ} (hd : P.IsSymmetrizer d)
include hd

/-- The lattice `M_ℓ` is stable under the reflections. -/
theorem reflection_mem_levelLattice (i : ι) {x : M} (hx : x ∈ P.levelLattice d ℓ) :
    P.reflection i x ∈ P.levelLattice d ℓ := by
  rw [levelLattice_def] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    dsimp only
    rw [map_nsmul, ← root_reflectionPerm, ← hd.rootLevel_reflectionPerm ℓ i j]
    exact P.rootLevel_smul_root_mem_levelLattice d ℓ _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

variable [NeZero ℓ]

/-- `ℓ_j` divides `ℓ_i ⟨α_i, α_j^∨⟩`. -/
theorem rootLevel_dvd_rootLevel_mul_pairing (i j : ι) :
    (rootLevel d ℓ j : ℤ) ∣ rootLevel d ℓ i * P.pairing i j := by
  obtain ⟨k, hk⟩ := hd.gcd_dvd_gcd_mul_pairingIn ℓ j i
  have hpair : P.pairingIn ℤ i j = P.pairing i j := by
    rw [← P.algebraMap_pairingIn ℤ i j]; simp
  rw [hpair] at hk
  have hi : (rootLevel d ℓ i : ℤ) * (ℓ.gcd (d i) : ℕ) = ℓ := by exact_mod_cast rootLevel_mul_gcd i
  have hj : (rootLevel d ℓ j : ℤ) * (ℓ.gcd (d j) : ℕ) = ℓ := by exact_mod_cast rootLevel_mul_gcd j
  have h0 : ((ℓ.gcd (d i) : ℕ) : ℤ) * (ℓ.gcd (d j) : ℕ) ≠ 0 := by
    have h (m : ℕ) : ((ℓ.gcd m : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)).ne'
    exact mul_ne_zero (h _) (h _)
  refine ⟨k, mul_right_cancel₀ h0 ?_⟩
  linear_combination ((ℓ.gcd (d j) : ℕ) : ℤ) * P.pairing i j * hi -
    ((ℓ.gcd (d j) : ℕ) : ℤ) * P.pairing i j * hj + (rootLevel d ℓ j : ℤ) * (ℓ.gcd (d j) : ℕ) * hk

/-- **The lattice `M_ℓ` is spanned by the multiples `ℓ_i α_i` of the simple roots.** -/
theorem levelLattice_eq_closure_support [Finite ι] [P.IsReduced] (b : P.Base) :
    P.levelLattice d ℓ =
      AddSubgroup.closure ((fun i ↦ rootLevel d ℓ i • P.root i) '' b.support) := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_)
    (AddSubgroup.closure_mono (image_subset_range _ _))
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hrefl (i j : ι) : rootLevel d ℓ (P.reflectionPerm j i) • P.root (P.reflectionPerm j i) =
      rootLevel d ℓ i • P.root i - (rootLevel d ℓ i * P.pairing i j) • P.root j := by
    rw [hd.rootLevel_reflectionPerm, root_reflectionPerm, reflection_apply, smul_sub,
      root_coroot'_eq_pairing, mul_smul, natCast_zsmul]
  induction i using b.induction_reflect with
  | h₀ i hi =>
    rw [SetLike.mem_coe, hrefl, pairing_same, mul_comm, mul_smul, natCast_zsmul]
    exact sub_mem hi (zsmul_mem hi 2)
  | h₁ i hi => exact AddSubgroup.subset_closure (mem_image_of_mem _ hi)
  | h₂ i j hi hj =>
    obtain ⟨k, hk⟩ := hd.rootLevel_dvd_rootLevel_mul_pairing (ℓ := ℓ) i j
    rw [SetLike.mem_coe, hrefl, hk, mul_comm, mul_smul, natCast_zsmul]
    exact sub_mem hi (zsmul_mem (AddSubgroup.subset_closure (mem_image_of_mem _ hj)) k)

section Radical

variable [Finite ι] [P.IsReduced] {b : P.Base} {H : Type*} [CommGroup H] {u : H}
  (hu : orderOf u = ℓ)
include hu

/-- A character with values `u ^ (d_i m_i)` at the simple roots is trivial on `M_ℓ`. -/
theorem map_ofAdd_eq_one_of_mem_levelLattice {χ : Multiplicative M →* H} {m : ι → ℤ}
    (hχ : ∀ i ∈ b.support, χ (ofAdd (P.root i)) = u ^ (d i * m i)) {x : M}
    (hx : x ∈ P.levelLattice d ℓ) : χ (ofAdd x) = 1 := by
  rw [hd.levelLattice_eq_closure_support b] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    dsimp only
    rw [ofAdd_nsmul, map_pow, hχ i hi, ← zpow_natCast, ← zpow_mul,
      ← orderOf_dvd_iff_zpow_eq_one, hu]
    have h : ℓ ∣ rootLevel d ℓ i * d i := by
      obtain ⟨k, hk⟩ := ℓ.gcd_dvd_right (d i)
      refine ⟨k, ?_⟩
      calc rootLevel d ℓ i * d i = rootLevel d ℓ i * (ℓ.gcd (d i) * k) := congrArg _ hk
        _ = ℓ * k := by rw [← mul_assoc, rootLevel_mul_gcd]
    obtain ⟨k, hk⟩ := h
    refine ⟨k * m i, ?_⟩
    have hk' : (rootLevel d ℓ i : ℤ) * d i = ℓ * k := by exact_mod_cast hk
    linear_combination m i * hk'
  | zero => rw [ofAdd_zero, map_one]
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, mul_one]
  | neg x _ hx => rw [ofAdd_neg, map_inv, hx, inv_one]

variable {G : Type*} [Monoid G] {B : Multiplicative M →* G →* H} {y : G → ι → ℤ}
  (hB : ∀ i ∈ b.support, ∀ g, B (ofAdd (P.root i)) g = u ^ (d i * y g i))
include hB

/-- An element of `M_ℓ` pairs trivially with every point. -/
theorem pairing_eq_one_of_mem_levelLattice {x : M} (hx : x ∈ P.levelLattice d ℓ) :
    B (ofAdd x) = 1 :=
  MonoidHom.ext fun g ↦ hd.map_ofAdd_eq_one_of_mem_levelLattice (b := b) hu
    (χ := (MonoidHom.eval g).comp B) (m := y g) (fun i hi ↦ hB i hi g) hx

variable (hy : ∀ i ∈ b.support, ∃ g, y g i ≡ 1 [ZMOD ℓ] ∧
  ∀ j ∈ b.support, j ≠ i → y g j ≡ 0 [ZMOD ℓ])
include hy

/-- **The radical of the pairing on the root lattice is `M_ℓ`**, if for each simple root `α_i` some
point `g` has `y_j(g) ≡ δ_ij` modulo `ℓ`. -/
theorem pairing_eq_one_iff_mem_levelLattice {x : M} (hx : x ∈ P.rootSpan ℤ) :
    B (ofAdd x) = 1 ↔ x ∈ P.levelLattice d ℓ := by
  refine ⟨fun h ↦ ?_, hd.pairing_eq_one_of_mem_levelLattice hu hB⟩
  rw [rootSpan, ← b.span_int_root_support, Submodule.mem_span_image_finset_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨g, hg1, hg0⟩ := hy i i.property
  -- At the point dual to `α_i` the pairing is `u ^ (c_i d_i)`, so `ℓ` divides `c_i d_i`.
  have h1 : (ℓ : ℤ) ∣ ∑ j, c j * (d j * y g j) := by
    rw [← hu, orderOf_dvd_iff_zpow_eq_one, ← Finset.prod_zpow_eq_zpow_sum]
    have h2 := DFunLike.congr_fun h g
    rw [ofAdd_sum, map_prod, prod_apply, one_apply] at h2
    rw [← h2]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [ofAdd_zsmul, map_zpow, pow_apply, hB j j.property, ← zpow_mul, mul_comm]
  have h4 : (ℓ : ℤ) ∣ c i * d i := by
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : (ℓ : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, c j * (d j * y g j) :=
      Finset.dvd_sum fun j hj ↦ ((Int.modEq_zero_iff_dvd.mp (hg0 j j.property fun h ↦
        Finset.ne_of_mem_erase hj (Subtype.ext h))).mul_left _).mul_left _
    have h3 := dvd_sub ((dvd_add_left h2).mp h1) (hg1.symm.dvd.mul_left (c i * d i))
    convert h3 using 1
    ring
  have h5 : (rootLevel d ℓ i : ℤ) ∣ c i := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h4
    have hpos := Nat.gcd_pos_of_pos_left (d i) (NeZero.pos ℓ)
    rw [rootLevel_def]
    refine (Nat.coprime_div_gcd_div_gcd hpos).dvd_of_dvd_mul_right (n := d i / ℓ.gcd (d i)) ?_
    rw [← Nat.mul_div_assoc _ (ℓ.gcd_dvd_right (d i))]
    exact Nat.div_dvd_div (ℓ.gcd_dvd_left (d i)) h4
  obtain ⟨k, hk⟩ := h5
  rw [hk, mul_comm, mul_smul, natCast_zsmul]
  exact zsmul_mem (P.rootLevel_smul_root_mem_levelLattice d ℓ i) k

end Radical

/-- **The evaluations at a root of unity separate the classes modulo `M_ℓ`.** Let `u` have order
`ℓ`, let `B(α_i, g) = u ^ (d_i y_i(g))` and `r(α_i) = u ^ d_i`, and for each simple root `α_i` let
some point `g` have `y_j(g) ≡ δ_ij` modulo `ℓ`. An element `f` of the group algebra supported on one
coset of the root lattice has image `0` in the group algebra of `M ⧸ M_ℓ` exactly when all the
evaluations `e^x ↦ r(x) B(x, g)` vanish on `f`. -/
theorem mapDomain_mk_levelLattice_eq_zero_iff [Finite ι] [P.IsReduced] {b : P.Base}
    {R G : Type*} [CommRing R] [IsDomain R] [Monoid G] {u : Rˣ} (hu : orderOf u = ℓ)
    {B : Multiplicative M →* G →* Rˣ} {y : G → ι → ℤ}
    (hB : ∀ i ∈ b.support, ∀ g, B (ofAdd (P.root i)) g = u ^ (d i * y g i))
    (hy : ∀ i ∈ b.support, ∃ g, y g i ≡ 1 [ZMOD ℓ] ∧
      ∀ j ∈ b.support, j ≠ i → y g j ≡ 0 [ZMOD ℓ])
    {r : Multiplicative M →* Rˣ} (hr : ∀ i ∈ b.support, r (ofAdd (P.root i)) = u ^ d i)
    {f : AddMonoidAlgebra R M}
    (hf : ∀ x ∈ f.coeff.support, ∀ x' ∈ f.coeff.support, x - x' ∈ P.rootSpan ℤ) :
    AddMonoidAlgebra.mapDomain (QuotientAddGroup.mk' (P.levelLattice d ℓ)) f = 0 ↔
      ∀ g, AddMonoidAlgebra.lift R R M (AddMonoidAlgebra.pairingChar B r g) f = 0 :=
  AddMonoidAlgebra.mapDomain_mk_eq_zero_iff_forall_lift_pairingChar
    (fun _ ht ↦ hd.pairing_eq_one_of_mem_levelLattice hu hB ht)
    (fun _ ht ↦ hd.map_ofAdd_eq_one_of_mem_levelLattice (b := b) (m := 1) hu
      (fun i hi ↦ by simp [hr i hi]) ht)
    fun x hx x' hx' h ↦
      (hd.pairing_eq_one_iff_mem_levelLattice hu hB hy (hf x hx x' hx')).mp h

end IsSymmetrizer

end RootPairing
