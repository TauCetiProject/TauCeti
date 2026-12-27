/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.CubicTorus.Star
public import TauCeti.Algebra.TemperleyLieb.CubicTorus.Trace
public import TauCeti.Algebra.TemperleyLieb.Star
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
-- Private: positive trace quotients, the `A_5` path model, its walk counts and `√3` arithmetic are
-- used only inside proofs.
import TauCeti.Algebra.TemperleyLieb.Quotient.Positivity
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.RingTheory.TraceFunctional.Positive

/-!
# The Jones quotient at `δ = √3` as the inversion-fixed cubic quantum torus

Let `F_m = cubicHom m : TemperleyLieb ℂ (√3 : ℂ) m →ₐ[ℂ] C_(m-1)` be the comparison map of
`TauCeti.Algebra.TemperleyLieb.CubicTorus.Basic` into the inversion-fixed cubic quantum torus,
`e j ↦ √3 p_j`. By `TauCeti.Algebra.TemperleyLieb.CubicTorus.Trace`, every Markov trace at
`δ = √3` is `tr m = (√3) ^ m s_(m-1) ∘ F_m`, where `s_N` is the scalar coefficient.

The cubic projections are self-adjoint, so `F_m` intertwines the analytic adjoint of the
Temperley–Lieb algebra with the adjoint of the cubic quantum torus (`coe_cubicHom_star`). Since
`s_N` is a faithful positive functional (`nullSubmodule_cubicStarPositiveFunctional`), an element
`x` of the trace radical `R_m = {x | ∀ y, tr m (x * y) = 0}` satisfies
`s(F_m(x)⋆ F_m(x)) = 0`, hence `F_m x = 0`; conversely `F_m x = 0` kills every `tr m (x * y)`. So
the kernel of `F_m` is exactly the trace radical (`IsMarkovTrace.traceRadical_eq_ker_cubicHom`),
without any use of surjectivity, and `F_m` induces an injective algebra map from the Jones quotient
`TL_m ⧸ R_m` into `C_(m-1)` carrying the quotient trace to `(√3) ^ m s_(m-1)`
(`IsMarkovTrace.quotientCubicHom`).

Surjectivity follows by counting dimensions. Since `√3 = 2 cos (π / 6)`, the path model on the
Dynkin graph `A_5` identifies the Jones quotient with the path algebra of `A_5`
(`IsMarkovTrace.discreteQuotientEquiv`), whose dimension is the sum of the squared numbers of
`m`-step walks from an end vertex. That sum is `(3 ^ (m - 1) + 1) / 2`
(`SimpleGraph.sum_sq_card_endpointWalk_pathGraph_five`), which is also the dimension of
`C_(m-1)` (`finrank_cubicFixed`). So the injective map from the Jones quotient is onto, and the
Jones quotient at `√3` is `C_(m-1)` (`IsMarkovTrace.quotientCubicEquiv`). Since the quantum
integers at `√3` are `1, √3, 2, √3, 1, 0`, the Jones–Wenzl projection on five strands is
negligible, and `F_5` annihilates it (`cubicHom_jonesWenzl_five`).

## Main definitions

* `TauCeti.TemperleyLieb.cubicStarAlgHom`: `F_m` as a star-algebra map into `CubicTorus (m - 1)`,
  with values in the star subalgebra `cubicFixedStarSubalgebra (m - 1)`.
* `TauCeti.TemperleyLieb.IsMarkovTrace.quotientCubicHom`: the injective algebra map from the
  trace-radical quotient of `TemperleyLieb ℂ (√3 : ℂ) m` into `cubicFixed (m - 1)`.
* `TauCeti.TemperleyLieb.IsMarkovTrace.quotientCubicEquiv`: the same map as an algebra
  isomorphism.

## Main results

* `TauCeti.TemperleyLieb.coe_cubicHom_star`: `F_m` preserves the adjoints.
* `TauCeti.TemperleyLieb.IsMarkovTrace.traceRadical_eq_ker_cubicHom` and
  `TauCeti.TemperleyLieb.IsMarkovTrace.cubicHom_eq_zero_iff`: the kernel of `F_m` is the trace
  radical.
* `TauCeti.TemperleyLieb.IsMarkovTrace.quotientCubicHom_injective`: the induced map on the Jones
  quotient is injective.
* `TauCeti.TemperleyLieb.IsMarkovTrace.quotientTrace_eq_mul_cubicScalarCoefficient_quotientCubicHom`
  : it carries the quotient trace to `(√3) ^ m` times the scalar coefficient.
* `TauCeti.TemperleyLieb.IsMarkovTrace.finrank_quotient_traceRadical_sqrt_three`: the Jones
  quotient at `√3` on `m` strands has dimension `(3 ^ (m - 1) + 1) / 2`.
* `TauCeti.TemperleyLieb.cubicHom_surjective`: `F_m` is onto `cubicFixed (m - 1)`.
* `TauCeti.TemperleyLieb.exists_cubicFixedModel`: the cubic model at `√3`, packaging the
  generator values, surjectivity, adjoints, the trace identity and the kernel.
* `TauCeti.TemperleyLieb.cubicHom_jonesWenzl_five`: `F_5` annihilates the five-strand Jones–Wenzl
  projection.

## References

* V. F. R. Jones, *A polynomial invariant for knots via von Neumann algebras*, Bull. Amer. Math.
  Soc. 12 (1985), 103–111, p. 107.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989 (path algebras of `A_n` and the Jones quotients).
* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Sections 4.3–4.5, for trace radicals
  and the Jones quotients.
-/

public section

open scoped ComplexOrder

namespace TauCeti.TemperleyLieb

/-- The cubic comparison map intertwines the analytic adjoint of the Temperley–Lieb algebra with
the adjoint of the cubic quantum torus. -/
@[simp]
theorem coe_cubicHom_star {m : ℕ} (x : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m) :
    (cubicHom m (star x) : CubicTorus (m - 1)) = star (cubicHom m x : CubicTorus (m - 1)) :=
  (map_star_iff (F := (cubicFixed (m - 1)).val.comp (cubicHom m))).2
    (fun j ↦ by simp [IsSelfAdjoint, star_smul]) x

/-- The cubic comparison map `F_m`, as a star-algebra map into the cubic quantum torus. Its values
lie in the star subalgebra `cubicFixedStarSubalgebra (m - 1)` (`cubicStarAlgHom_mem`). -/
noncomputable def cubicStarAlgHom (m : ℕ) :
    TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m →⋆ₐ[ℂ] CubicTorus (m - 1) :=
  { (cubicFixed (m - 1)).val.comp (cubicHom m) with map_star' := coe_cubicHom_star }

@[simp]
theorem cubicStarAlgHom_apply {m : ℕ} (x : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m) :
    cubicStarAlgHom m x = cubicHom m x :=
  (rfl)

/-- The star-algebra form of `F_m` takes values in the inversion-fixed star subalgebra. -/
theorem cubicStarAlgHom_mem {m : ℕ} (x : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m) :
    cubicStarAlgHom m x ∈ cubicFixedStarSubalgebra (m - 1) :=
  mem_cubicFixedStarSubalgebra.2 (cubicHom m x).property

namespace IsMarkovTrace

variable {tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt 3 : ℂ) n →ₗ[ℂ] ℂ}

/-- **The kernel of the cubic comparison map is the trace radical**: for every Markov trace `tr`
at `δ = √3`, `RingHom.ker (cubicHom m)` is the radical of the trace form of `tr m`. -/
theorem traceRadical_eq_ker_cubicHom (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    (tr m).traceRadical (htr.map_mul_comm m) =
      RingHom.ker (cubicHom m : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m →+* cubicFixed (m - 1)) := by
  have hne : (Real.sqrt 3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by simp)
  -- `tr m` is `(√3) ^ m` times the pullback `τ` of the faithful positive trace `s_(m-1)`, so both
  -- have the same radical, which is the kernel of the pullback map.
  let τ : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m →ₗ[ℂ] ℂ :=
    cubicScalarCoefficient (m - 1) ∘ₗ (cubicStarAlgHom m).toAlgHom.toLinearMap
  have hτ : ∀ x y, τ (x * y) = τ (y * x) := fun x y ↦ by
    simp only [τ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      cubicScalarCoefficient_mul_comm]
  have hrad : (tr m).traceRadical (htr.map_mul_comm m) = τ.traceRadical hτ := by
    ext x
    simp [τ, htr.apply_eq_mul_cubicScalarCoefficient_cubicHom, hne]
  rw [hrad, LinearMap.traceRadical_eq_ker_of_nullSubmodule_eq_bot τ hτ
    (cubicStarPositiveFunctional (m - 1)) nullSubmodule_cubicStarPositiveFunctional
    (cubicStarAlgHom m) fun a ↦ by simp [τ]]
  ext x
  simp [RingHom.mem_ker]

/-- The cubic comparison map kills `x` exactly when `x` lies in the trace radical, that is,
`tr m (x * y) = 0` for every `y`. -/
theorem cubicHom_eq_zero_iff (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) {m : ℕ}
    (x : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m) :
    cubicHom m x = 0 ↔ ∀ y, tr m (x * y) = 0 := by
  rw [← RingHom.coe_coe (cubicHom m), ← RingHom.mem_ker,
    ← htr.traceRadical_eq_ker_cubicHom m, LinearMap.mem_traceRadical]

/-- The **Jones quotient at `δ = √3` embeds in the inversion-fixed cubic quantum torus**: the
injective algebra map `TL_m ⧸ R_m →ₐ[ℂ] C_(m-1)` induced by the cubic comparison map. -/
noncomputable def quotientCubicHom (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    (TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m ⧸ (tr m).traceRadical (htr.map_mul_comm m)) →ₐ[ℂ]
      cubicFixed (m - 1) :=
  (Ideal.kerLiftAlg (cubicHom m)).comp
    (Ideal.quotientEquivAlgOfEq ℂ (htr.traceRadical_eq_ker_cubicHom m)).toAlgHom

/-- `quotientCubicHom` evaluates on a quotient representative via `cubicHom`. -/
@[simp]
theorem quotientCubicHom_mk (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ)
    (x : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m) :
    htr.quotientCubicHom m (Ideal.Quotient.mk ((tr m).traceRadical (htr.map_mul_comm m)) x) =
      cubicHom m x := by
  simp [quotientCubicHom]

/-- The induced map on the Jones quotient at `δ = √3` is injective. -/
theorem quotientCubicHom_injective (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    Function.Injective (htr.quotientCubicHom m) :=
  (Ideal.kerLiftAlg_injective (cubicHom m)).comp
    (Ideal.quotientEquivAlgOfEq ℂ (htr.traceRadical_eq_ker_cubicHom m)).injective

/-- The induced trace on the Jones quotient at `δ = √3` is `(√3) ^ m` times the scalar coefficient
under `quotientCubicHom`. -/
theorem quotientTrace_eq_mul_cubicScalarCoefficient_quotientCubicHom
    (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ)
    (q : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m ⧸ (tr m).traceRadical (htr.map_mul_comm m)) :
    (tr m).quotientTrace (htr.map_mul_comm m) q =
      (Real.sqrt 3 : ℂ) ^ m * cubicScalarCoefficient (m - 1) (htr.quotientCubicHom m q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [htr.apply_eq_mul_cubicScalarCoefficient_cubicHom]

/-- **The dimension of the Jones quotient at `δ = √3`**: the `m`-strand trace-radical quotient
has complex dimension `(3 ^ (m - 1) + 1) / 2`, the sum of the squared numbers of `m`-step walks
from an end vertex of `A_5`. -/
@[simp]
theorem finrank_quotient_traceRadical_sqrt_three
    (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    Module.finrank ℂ (htr.Quotient m) = (3 ^ (m - 1) + 1) / 2 := by
  have hδ : Real.sqrt 3 = 2 * Real.cos (Real.pi / (6 : ℕ)) := by
    rw [Nat.cast_ofNat, Real.cos_pi_div_six]
    ring
  rw [(htr.discreteQuotientEquiv (by norm_num) hδ m).toLinearEquiv.finrank_eq,
    finrank_pathAlgebra_of_fintype]
  exact SimpleGraph.sum_sq_card_endpointWalk_pathGraph_five m

end IsMarkovTrace

/-- **The cubic comparison map is onto**: `F_m = cubicHom m` maps `TemperleyLieb ℂ (√3 : ℂ) m`
onto the inversion-fixed cubic quantum torus `cubicFixed (m - 1)`. -/
theorem cubicHom_surjective (m : ℕ) : Function.Surjective (cubicHom m) := by
  have htr := isMarkovTrace_cubicTrace
  -- The induced map on the Jones quotient is injective between spaces of equal finite dimension.
  have hrank : Module.finrank ℂ (htr.Quotient m) = Module.finrank ℂ (cubicFixed (m - 1)) := by
    rw [htr.finrank_quotient_traceRadical_sqrt_three, finrank_cubicFixed]
  have hpos : 0 < Module.finrank ℂ (cubicFixed (m - 1)) := by
    rw [finrank_cubicFixed]
    exact Nat.div_pos (by have := Nat.one_le_pow (m - 1) 3 (by norm_num); omega) two_pos
  have := Module.finite_of_finrank_pos hpos
  have := Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (htr.quotientCubicHom m).toLinearMap)).1 (htr.quotientCubicHom_injective m)
  intro y
  obtain ⟨q, hq⟩ := hsurj y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x, by simpa using hq⟩

namespace IsMarkovTrace

variable {tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt 3 : ℂ) n →ₗ[ℂ] ℂ}

/-- The induced map on the Jones quotient at `δ = √3` is onto. -/
theorem quotientCubicHom_surjective (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    Function.Surjective (htr.quotientCubicHom m) := fun y ↦
  let ⟨x, hx⟩ := cubicHom_surjective m y
  ⟨Ideal.Quotient.mk _ x, by rw [quotientCubicHom_mk, hx]⟩

/-- **The Jones quotient at `δ = √3` is the inversion-fixed cubic quantum torus**: the algebra
isomorphism `TL_m ⧸ R_m ≃ₐ[ℂ] C_(m-1)` induced by the cubic comparison map. -/
noncomputable def quotientCubicEquiv (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    htr.Quotient m ≃ₐ[ℂ] cubicFixed (m - 1) :=
  AlgEquiv.ofBijective (htr.quotientCubicHom m)
    ⟨htr.quotientCubicHom_injective m, htr.quotientCubicHom_surjective m⟩

/-- `quotientCubicEquiv` evaluates as the induced map `quotientCubicHom`. -/
@[simp]
theorem quotientCubicEquiv_apply (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ)
    (q : htr.Quotient m) :
    htr.quotientCubicEquiv m q = htr.quotientCubicHom m q :=
  (rfl)

/-- `(quotientCubicEquiv m).symm` maps `cubicHom m x` back to the quotient class of `x`. -/
@[simp]
theorem quotientCubicEquiv_symm_cubicHom (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ)
    (x : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m) :
    (htr.quotientCubicEquiv m).symm (cubicHom m x) = Ideal.Quotient.mk (htr.traceRadical m) x :=
  (htr.quotientCubicEquiv m).injective (by simp)

/-- Transporting the quotient trace across `(quotientCubicEquiv m).symm` gives `(√3) ^ m` times
the scalar coefficient. -/
@[simp]
theorem quotientTrace_quotientCubicEquiv_symm (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr)
    (m : ℕ) (y : cubicFixed (m - 1)) :
    (tr m).quotientTrace (htr.map_mul_comm m) ((htr.quotientCubicEquiv m).symm y) =
      (Real.sqrt 3 : ℂ) ^ m * cubicScalarCoefficient (m - 1) y := by
  rw [htr.quotientTrace_eq_mul_cubicScalarCoefficient_quotientCubicHom, ← quotientCubicEquiv_apply,
    AlgEquiv.apply_symm_apply]

end IsMarkovTrace

/-- **The cubic model of `TemperleyLieb ℂ (√3 : ℂ) m`** (Jones, printed p. 107). For every Markov
trace `tr` at loop value `√3` and every `m : ℕ`, there is a surjective algebra homomorphism `F`
onto the inversion-fixed cubic quantum torus `cubicFixed (m - 1)`, sending each generator `e j` to
`(√3 : ℂ) • cubicProjection (m - 1) j`, intertwining the analytic adjoint with the adjoint of the
torus, expressing `tr m` as `(√3) ^ m` times the scalar coefficient, and with kernel the trace
radical `{x | ∀ y, tr m (x * y) = 0}`. So the Jones quotient at `√3` is `cubicFixed (m - 1)`. -/
theorem exists_cubicFixedModel {tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt 3 : ℂ) n →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace ℂ (Real.sqrt 3 : ℂ) tr) (m : ℕ) :
    ∃ F : TemperleyLieb ℂ (Real.sqrt 3 : ℂ) m →ₐ[ℂ] cubicFixed (m - 1),
      (∀ j : Fin (m - 1),
        (F (e (Real.sqrt 3 : ℂ) j) : CubicTorus (m - 1)) =
          (Real.sqrt 3 : ℂ) • cubicProjection (m - 1) j) ∧
      Function.Surjective F ∧
      (∀ x, (F (star x) : CubicTorus (m - 1)) = star (F x : CubicTorus (m - 1))) ∧
      (∀ x, tr m x = (Real.sqrt 3 : ℂ) ^ m * cubicScalarCoefficient (m - 1) (F x)) ∧
      (∀ x, F x = 0 ↔ ∀ y, tr m (x * y) = 0) :=
  ⟨cubicHom m, coe_cubicHom_e m, cubicHom_surjective m, coe_cubicHom_star,
    htr.apply_eq_mul_cubicScalarCoefficient_cubicHom m, htr.cubicHom_eq_zero_iff⟩

/-- At `δ = √3`, the cubic comparison map annihilates the five-strand Jones–Wenzl projection: the
quantum integers `[1], …, [5]` are `1, √3, 2, √3, 1`, and `[6] = 0`. -/
@[simp]
theorem cubicHom_jonesWenzl_five : cubicHom 5 (jonesWenzl (Real.sqrt 3 : ℂ) 5) = 0 := by
  have hsqrt : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 :=
    Complex.mul_self_ofReal_sqrt zero_le_three
  have hunits : ∀ k ∈ Finset.Icc 1 5, IsUnit (qInt ℂ (Real.sqrt 3 : ℂ) k) := by
    intro k hk
    obtain ⟨hk1, hk5⟩ := Finset.mem_Icc.mp hk
    interval_cases k
    · simp
    · simp [qInt_two]
    · simp [qInt_three_of_mul_self_eq_three hsqrt]
    · simp [qInt_four_of_mul_self_eq_three hsqrt]
    · simp [qInt_five_of_mul_self_eq_three hsqrt]
  rw [← RingHom.coe_coe (cubicHom 5), ← RingHom.mem_ker,
    ← isMarkovTrace_cubicTrace.traceRadical_eq_ker_cubicHom 5,
    isMarkovTrace_cubicTrace.jonesWenzl_mem_traceRadical_iff hunits]
  exact qInt_six_of_mul_self_eq_three hsqrt

end TauCeti.TemperleyLieb
