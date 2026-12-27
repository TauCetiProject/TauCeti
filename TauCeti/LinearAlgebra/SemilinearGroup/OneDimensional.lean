/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.Card
public import TauCeti.LinearAlgebra.SemilinearGroup.Scalars
import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Semilinear groups in dimension one

In a field of order `p ^ e` the scalar group is cyclic and acts regularly on
nonzero vectors of a line. Its normalizer `ΓL₁` has order `(p ^ e - 1) * e`.
We describe the maps in this normalizer in field coordinates and give the
transitivity criterion for overgroups of the scalars without choosing coordinates.
-/

public section

namespace TauCeti

open DistribMulAction Module

/-- Over a division ring, the semilinear maps of a line in coordinates are left
scalar multiples of ring automorphisms. -/
theorem mem_semilinearGroup_self_iff (K : Type*) [DivisionRing K] {f : K ≃ₗ[ℤ] K} :
    f ∈ semilinearGroup K K ↔ ∃ a : Kˣ, ∃ σ : RingAut K, ∀ x : K, f x = a * σ x := by
  rw [mem_semilinearGroup_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    let a := Units.mk0 (f 1) (f.map_ne_zero_iff.mpr one_ne_zero)
    refine ⟨a, σ.trans (Units.conjRingEquiv a⁻¹), fun x ↦ ?_⟩
    rw [RingEquiv.trans_apply, Units.conjRingEquiv_apply, inv_inv, ← mul_assoc,
      ← mul_assoc, Units.mul_inv, one_mul]
    simpa [a] using hσ x 1
  · rintro ⟨a, σ, ha⟩
    refine ⟨σ.trans (Units.conjRingEquiv a), fun c x ↦ ?_⟩
    simp [ha, mul_assoc]

section

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- On a line there is a unique scalar automorphism taking one nonzero vector
to another. -/
theorem existsUnique_mem_range_toModuleAut_apply_eq (hV : finrank K V = 1)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃! f : (toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range, f.val v = w := by
  obtain ⟨a, ha⟩ := exists_units_smul_eq_of_finrank_eq_one hV hw hv
  refine ⟨⟨_, a, rfl⟩, ha, ?_⟩
  rintro ⟨_, b, rfl⟩ hb
  have hab : b = a := Units.ext (smul_left_injective K hv (hb.trans ha.symm))
  subst b
  rfl

/-- Every additive automorphism group containing the scalars of a line
is transitive on its nonzero vectors. -/
theorem exists_mem_apply_eq_of_range_toModuleAut_le (hV : finrank K V = 1)
    {H : Subgroup (V ≃ₗ[ℤ] V)} (hH : (toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range ≤ H)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) : ∃ f ∈ H, f v = w := by
  obtain ⟨f, hf, -⟩ := existsUnique_mem_range_toModuleAut_apply_eq hV hv hw
  exact ⟨f, hH f.property, hf⟩

end

variable (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]

/-- The semilinear group of a line over a field of order `p ^ e` has order
`(p ^ e - 1) * e`. -/
theorem natCard_semilinearGroup_of_finrank_eq_one (hV : finrank K V = 1)
    {p e : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ e) :
    Nat.card (semilinearGroup K V) = (p ^ e - 1) * e := by
  have := Module.nontrivial_of_finrank_eq_succ hV
  have := Module.finite_of_finrank_eq_succ hV
  rw [natCard_semilinearGroup K V hp hK, natCard_linearEquiv_eq_natCard_GL K hV hV,
    natCard_GL, Fintype.card_fin, hK]
  simp [mul_comm]

end TauCeti
