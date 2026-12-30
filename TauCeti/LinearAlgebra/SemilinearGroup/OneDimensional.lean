/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.Card
public import TauCeti.LinearAlgebra.SemilinearGroup.Scalar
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

open Module

/-- The semilinear automorphisms of a ring as a left module over itself are
ring automorphisms followed by left multiplication by a unit. -/
theorem mem_semilinearGroup_self_iff (K : Type*) [Ring K] {f : K ≃ₗ[ℤ] K} :
    f ∈ semilinearGroup K K ↔ ∃ a : Kˣ, ∃ σ : RingAut K, ∀ x : K, f x = a * σ x := by
  rw [mem_semilinearGroup_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have h (x : K) : f x = σ x * f 1 := by simpa using hσ x 1
    have ha : IsUnit (f 1) := by
      rw [IsUnit.isUnit_iff_mulRight_bijective]
      convert f.bijective.comp σ.symm.bijective using 1
      ext x
      simp [h (σ.symm x)]
    let a := ha.unit
    refine ⟨a, σ.trans (Units.conjRingEquiv a⁻¹), fun x ↦ ?_⟩
    rw [RingEquiv.trans_apply, Units.conjRingEquiv_apply, inv_inv, ← mul_assoc,
      ← mul_assoc, Units.mul_inv, one_mul]
    exact h x
  · rintro ⟨a, σ, ha⟩
    refine ⟨σ.trans (Units.conjRingEquiv a), fun c x ↦ ?_⟩
    simp [ha, mul_assoc]

section

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- On a line there is a unique scalar automorphism taking one nonzero vector
to another. -/
theorem existsUnique_mem_scalarInt_apply_eq (hV : finrank K V = 1)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃! f : scalarInt K V, f.val v = w := by
  rw [← range_toModuleAut_eq_scalarInt]
  obtain ⟨a, ha⟩ := exists_units_smul_eq_of_finrank_eq_one hV hw hv
  refine ⟨⟨_, a, rfl⟩, ha, ?_⟩
  rintro ⟨_, b, rfl⟩ hb
  have hab : b = a := Units.ext (smul_left_injective K hv (hb.trans ha.symm))
  subst b
  rfl

/-- Every additive automorphism group containing the scalars of a line
is transitive on its nonzero vectors. -/
theorem exists_mem_apply_eq_of_scalarInt_le (hV : finrank K V = 1)
    {H : Subgroup (V ≃ₗ[ℤ] V)} (hH : scalarInt K V ≤ H)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) : ∃ f ∈ H, f v = w := by
  obtain ⟨f, hf, -⟩ := existsUnique_mem_scalarInt_apply_eq hV hv hw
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
