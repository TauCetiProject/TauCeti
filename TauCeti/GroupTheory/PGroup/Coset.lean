/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup

/-!
# Prime-power subgroups and cosets

A `p`-subgroup is contained in a conjugate of every subgroup whose index is prime to `p`.
This is the coset-action form of the fixed-point theorem
`IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card`: a fixed coset determines a conjugate
containing the acting subgroup. Neither the ambient group nor the acting subgroup needs to be
finite.

Applied in a quotient `G ⧸ C`, this places a normal subgroup `N` inside every subgroup `H ≥ C` of
index prime to `p`, as soon as every element of `N` has `p`-power order modulo `C`
(`Subgroup.le_of_not_dvd_index_of_forall_pow_mem`): the image of `N` is a normal `p`-subgroup of
`G ⧸ C`, so it lies in a conjugate of the image of `H`, hence in that image itself.
-/

public section

namespace IsPGroup

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {A : Subgroup G}

/-- A `p`-subgroup lies in a conjugate of any subgroup of index indivisible by `p`. -/
theorem exists_le_map_conj_of_not_dvd_index (hA : IsPGroup p A) (H : Subgroup G)
    (hH : ¬ p ∣ H.index) :
    ∃ g : G, A ≤ H.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨x, hx⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ H)
    (by simpa only [H.index_eq_card] using hH)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, ?_⟩
  rw [← MulAction.stabilizer_quotient H,
    ← MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  exact fun a ha => MulAction.mem_fixedPoints.mp hx (⟨a, ha⟩ : A)

end IsPGroup

namespace Subgroup

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- **A normal subgroup of `p`-power order modulo `C` lies in every `H ≥ C` of index prime to
`p`.** Let `N` and `C ≤ H` be normal subgroups of `G`, and suppose every element of `N` has a
`p`-power power in `C`. If `p ∤ [G : H]`, then `N ≤ H`. Neither `G` nor `N` need be finite. -/
theorem le_of_not_dvd_index_of_forall_pow_mem {N H C : Subgroup G} [N.Normal] [C.Normal]
    (hCH : C ≤ H) (hH : ¬ p ∣ H.index) (hN : ∀ g ∈ N, ∃ n : ℕ, g ^ p ^ n ∈ C) : N ≤ H := by
  let f := QuotientGroup.mk' C
  -- The image of `N` in `G ⧸ C` is a `p`-group, and `H` has the same index as its image.
  have hP : IsPGroup p (N.map f) := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨n, hn⟩ := hN g hg
    exact ⟨n, Subtype.ext (by simpa [f] using (QuotientGroup.eq_one_iff _).mpr hn)⟩
  have hidx : (H.map f).index = H.index :=
    index_map_eq _ (QuotientGroup.mk'_surjective C) (by rwa [QuotientGroup.ker_mk'])
  obtain ⟨x, hx⟩ := hP.exists_le_map_conj_of_not_dvd_index (H.map f) (hidx ▸ hH)
  intro g hg
  -- As the image of `N` is normal, `x (f g) x⁻¹` lies in it, hence in `x (H.map f) x⁻¹`.
  obtain ⟨y, hy, hyx⟩ := mem_map.mp
    (hx ((inferInstance : (N.map f).Normal).conj_mem _ (mem_map_of_mem f hg) x))
  have hyg : y = f g := by simpa using hyx
  obtain ⟨h, hh, hfh⟩ := mem_map.mp (hyg ▸ hy)
  simpa using H.mul_mem hh (hCH (QuotientGroup.eq.mp hfh))

end Subgroup
