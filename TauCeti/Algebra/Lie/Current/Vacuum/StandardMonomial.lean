/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finsupp.StandardMonomial
public import TauCeti.Algebra.Lie.Current.Vacuum.Basic
import TauCeti.Algebra.Lie.Current.OrderedMonomial

/-!
# Ordered monomials in the creation modes span the vacuum module

Let `V = U / I₀` be the vacuum module of the residue central extension of an invariant symmetric
form on a Lie algebra `L` over a commutative ring, at a central value `a`, and let `b` be a family
which spans `L`. The creation modes `t⁻ⁿ⁻¹ ⊗ bᵢ`, `n : ℕ`, span a complement of the nonnegative
currents and the central element. So `V` is spanned by the vectors `x₁ ⋯ xᵣ |0⟩` for creation modes
`x₁ ≤ ⋯ ≤ xᵣ`, where the creation modes may be ordered in an arbitrary way
(`TauCeti.CurrentAlgebra.span_range_standardMonomial_smul_vacuum`). This is the elementary half of
the Poincaré--Birkhoff--Witt theorem for `V`, and it needs no hypothesis on the ground ring. The
choice of the order is useful for the study of maps out of `V`: an order adapted to a triangular
decomposition of `L` puts the modes which are easiest to control next to the vacuum.

The proof applies `TauCeti.CurrentAlgebra.exists_mem_span_pbwMonomial_sub_mk_mem_orderLeftIdeal` to
the creation modes. The monomials of `TauCeti.CurrentAlgebra.orderedMonomial` are different: they
involve modes of all orders, sorted by the order of the mode first.

## Main results

* `TauCeti.CurrentAlgebra.span_range_standardMonomial_smul_vacuum`: for every linear order on the
  creation modes, the ordered monomials in them span the vacuum module.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.2.4, for the monomial basis of the
  vacuum module.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UE" => UniversalEnvelopingAlgebra R (ofTwoCocycle c)

/-- **Ordered monomials in the creation modes span the vacuum module.** Let the family `b` span
`L`, and let the indices `(i, n)` of the creation modes `t⁻ⁿ⁻¹ ⊗ bᵢ` be enumerated by a linearly
ordered type `κ`. Then the vectors `x₁ ⋯ xᵣ |0⟩`, for creation modes `x₁ ≤ ⋯ ≤ xᵣ`, span the vacuum
module. -/
theorem span_range_standardMonomial_smul_vacuum {ι κ : Type*} [LinearOrder κ]
    {b : ι → L} (hb : ⊤ ≤ Submodule.span R (Set.range b)) {e : κ → ι × ℕ}
    (he : Function.Surjective e) :
    Submodule.span R (Set.range fun α : κ →₀ ℕ ↦
      standardMonomial (fun i ↦ envelopingι c a
        (HahnSeries.single (-((e i).2 : ℤ) - 1) (1 : R) ⊗ₜ[R] b (e i).1)) α •
          vacuum Φ hΦ hΦs a) = ⊤ := by
  let v : κ → ofTwoCocycle c := fun i ↦
    ofProd c (HahnSeries.single (-((e i).2 : ℤ) - 1) (1 : R) ⊗ₜ[R] b (e i).1, 0)
  -- The creation modes span a complement of the nonnegative currents and the central element.
  have hv : Submodule.span R (v '' {_i | True}) ⊔
      (orderExtensionLieSubalgebra Φ hΦ hΦs (0 : ℕ) : Submodule R (ofTwoCocycle c)) = ⊤ := by
    rw [eq_top_iff,
      ← (isCompl_map_truncSubmodule_orderExtensionLieSubalgebra Φ hΦ hΦs 0).sup_eq_top]
    refine sup_le_sup_right ?_ _
    rw [truncSubmodule_eq_span hb, Submodule.map_span_le]
    rintro _ ⟨⟨⟨m, i⟩, hm⟩, rfl⟩
    obtain ⟨j, hj⟩ := he (i, (-m - 1).toNat)
    refine Submodule.subset_span ⟨j, trivial, ?_⟩
    have h : -((-m - 1).toNat : ℤ) - 1 = m := by omega
    simp only [v, hj, h, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_toLinearMap,
      coe_ofProdLinearEquiv]
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨u, rfl⟩ := exists_smul_vacuum_eq x
  -- Replace `u` by a combination `w` of ordered monomials which is congruent to it modulo `I₀`.
  obtain ⟨w, hw, h⟩ := exists_mem_span_pbwMonomial_sub_mk_mem_orderLeftIdeal 0 hv u
  rw [Nat.cast_zero, ← smul_vacuum_eq_zero_iff, sub_smul, sub_eq_zero] at h
  rw [h]
  let g : UE →ₗ[R] VacuumModule Φ hΦ hΦs a :=
    (LinearMap.toSpanSingleton (CentralQuotient R (centralElement c) a) _
      (vacuum Φ hΦ hΦs a)).restrictScalars R ∘ₗ
        (CentralQuotient.mk (centralElement c) a).toLinearMap
  have hg (w : UE) : g w = CentralQuotient.mk (centralElement c) a w • vacuum Φ hΦ hΦs a := by
    simp [g]
  have hw' := Submodule.mem_map_of_mem (f := g) hw
  rw [Submodule.map_span, Set.image_image, hg] at hw'
  refine Submodule.span_mono ?_ hw'
  rintro _ ⟨α, -, rfl⟩
  refine ⟨α, ?_⟩
  simp only [hg, standardMonomial_def, pbwMonomial_def, map_list_prod, List.map_map,
    Function.comp_def, v, envelopingι_apply, CentralQuotient.ι_apply]

end TauCeti.CurrentAlgebra
