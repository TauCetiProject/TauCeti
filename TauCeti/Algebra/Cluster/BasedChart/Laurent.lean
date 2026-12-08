/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra
public import TauCeti.Algebra.Ring.Subsemiring.LaurentAdjoin

/-!
# Laurent adjunction in based charts

Normalized monomials act by conjugation on any subalgebra defined by monomial support.
Adjoining one invertible monomial extends the allowed exponents by all multiples of
its exponent. These lemmas are used to present a seed chart as a Laurent extension in
`TauCeti.Algebra.Cluster.Seed.OneExchange`.
-/

public section

open scoped Pointwise

namespace TauCeti.BasedChart

variable {R B L : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [AddCommGroup L]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

/-- A chart monomial normalizes every chart subalgebra defined by a set of exponents. -/
theorem toConjAct_monomial_smul_subalgebra (M : BasedChart u Λ B) {S : Type*}
    [SetLike S L] (N : S) (e : L) :
    ConjAct.toConjAct (M.monomial e) • (M.subalgebra N).toSubsemiring =
      (M.subalgebra N).toSubsemiring := by
  refine le_antisymm ?_ (Subsemiring.subset_pointwise_smul_iff.mpr ?_)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Subsemiring.mem_smul_pointwise_iff_exists _ _ _ |>.mp hb
    simpa only [Subalgebra.mem_toSubsemiring, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct] using M.monomial_mul_mul_inv_mem_subalgebra (N := N) e ha
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Subsemiring.mem_smul_pointwise_iff_exists _ _ _ |>.mp hb
    simpa only [Subalgebra.mem_toSubsemiring, ConjAct.units_smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv] using
        M.monomial_inv_mul_mul_mem_subalgebra (N := N) e ha

/-- Adjoining a monomial and its inverse allows an arbitrary integral multiple of its
exponent to be added to the coefficient exponents. -/
theorem laurentAdjoin_toSubsemiring_subalgebra (M : BasedChart u Λ B)
    (N : AddSubmonoid L) (e : L) :
    (M.subalgebra N).toSubsemiring.laurentAdjoin (M.monomial e) =
      (M.subalgebra (N ⊔ (AddSubgroup.zmultiples e).toAddSubmonoid)).toSubsemiring := by
  let C := (M.subalgebra N).toSubsemiring
  let A : Subalgebra R B :=
    { C.laurentAdjoin (M.monomial e) with
      algebraMap_mem' := fun r ↦ C.le_laurentAdjoin _ ((M.subalgebra N).algebraMap_mem r) }
  -- `A` has the same carrier as `C.laurentAdjoin (M.monomial e)`.
  have mem_A {b : B} : b ∈ A ↔ b ∈ C.laurentAdjoin (M.monomial e) := Iff.rfl
  refine le_antisymm (C.laurentAdjoin_le_iff.mpr ⟨?_, ?_, ?_⟩) ?_
  · have hN : M.subalgebra N ≤ M.subalgebra (N ⊔ (AddSubgroup.zmultiples e).toAddSubmonoid) := by
      rw [subalgebra_eq_adjoin, subalgebra_eq_adjoin]
      exact Algebra.adjoin_mono (Set.image_mono (SetLike.coe_subset_coe.mpr le_sup_left))
    exact fun b hb ↦ Subalgebra.mem_toSubsemiring.mpr (hN (Subalgebra.mem_toSubsemiring.mp hb))
  · exact Subalgebra.mem_toSubsemiring.mpr (M.monomial_mem_subalgebra
      (AddSubmonoid.mem_sup.mpr ⟨0, zero_mem _, e, AddSubgroup.mem_zmultiples _, zero_add _⟩))
  · refine Subalgebra.mem_toSubsemiring.mpr ?_
    rw [M.val_inv_monomial]
    apply Subalgebra.smul_mem _ (M.monomial_mem_subalgebra _) _
    exact AddSubmonoid.mem_sup.mpr ⟨0, zero_mem _, -e,
      (AddSubgroup.zmultiples e).neg_mem (AddSubgroup.mem_zmultiples e), zero_add _⟩
  have h : M.subalgebra (N ⊔ (AddSubgroup.zmultiples e).toAddSubmonoid) ≤ A := by
    rw [M.subalgebra_eq_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, d, hd, rfl⟩ := AddSubmonoid.mem_sup.mp ha
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hd
    apply (A.toSubmodule.smul_mem_iff_of_isUnit (u ^ Λ b (n • e)).isUnit).mp
    rw [← M.val_monomial_mul]
    obtain ⟨r, hr⟩ := M.exists_val_monomial_zpow e n
    have hn : (M.monomial (n • e) : B) ∈ A :=
      (A.toSubmodule.smul_mem_iff_of_isUnit r.isUnit).mp
        (mem_A.mpr (hr ▸ C.zpow_mem_laurentAdjoin (x := M.monomial e) n))
    exact A.mul_mem (mem_A.mpr (C.le_laurentAdjoin _ (Subalgebra.mem_toSubsemiring.mpr
      (M.monomial_mem_subalgebra hb)))) hn
  exact fun b hb ↦ mem_A.mp (h (Subalgebra.mem_toSubsemiring.mp hb))

end TauCeti.BasedChart
