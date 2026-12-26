/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Continuous
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential

/-!
# Derivations with coefficients in the continuous differentials

Let `B` be a complete algebra, not necessarily commutative, whose topology is defined by left
ideals, and let `c : F → Z(B)` be a continuous homomorphism from the coordinate algebra of the
`ι`-tuples of Laurent series (`TauCeti.LaurentCoordinateAlgebra`) to the center of `B`. Let
`δ (i,j)` be continuous derivations of `B` which tend to zero as `j → -∞`, locally uniformly: for
every `b`, the values `δ (i,j) b'` tend to zero as `j → -∞` and `b' → b`. This file attaches to a
continuous differential `ξ = ∑ f_(i,j) dq_(i,j)` of the coordinate algebra the derivation

`D_ξ (b) = ∑ c (f_(i,j)) * δ (i,j) b`

of `B` (`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.toDerivation`). It is a continuous
derivation, semilinear and continuous in `ξ`.

There is no condition on the coefficients `f_(i,j)` as `j → -∞`, and for the other indices `f_(i,j)`
only tends to zero, so both reasons for convergence are needed. Multiplication by `c f` is uniformly
small when `f` is small, since `c f` is central and the topology is defined by left ideals.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.toDerivation`: the map `ξ ↦ D_ξ`.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.hasSum_toDerivation_apply`: the series
  defining `D_ξ (b)`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.continuous_toDerivation`: `D_ξ` depends
  continuously on `ξ`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, for the derivations of the completed enveloping algebra attached to differentials
  on its center.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.LaurentCoordinateAlgebra

variable {ι k B : Type*} [CommRing k] [Ring B] [Algebra k B]

/-- Let `c` be a continuous homomorphism from the coordinate algebra to the center of an algebra
whose topology is defined by left ideals. Then multiplication by `c f` is uniformly small when `f`
is small. -/
theorem exists_nat_forall_center_mul_mem [TopologicalSpace B] [IsLinearTopology B B]
    {c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B} (hc : Continuous c) {U : Set B}
    (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f, proj N f = 0 → ∀ b : B, (c f : B) * b ∈ U := by
  obtain ⟨V, hV, hVU⟩ := (IsLinearTopology.hasBasis_submodule B).mem_iff.1 hU
  have hc₀ : Tendsto (fun f ↦ (c f : B)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtypeVal.comp hc).tendsto 0
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.tendsto_left_iff.1 hc₀ V hV
  refine ⟨N, fun f hf b ↦ hVU ?_⟩
  rw [← Subalgebra.mem_center_iff.1 (c f).property b]
  exact V.smul_mem b (hN hf)

namespace CompletedDifferential

variable [UniformSpace B] [IsUniformAddGroup B] [IsLinearTopology B B] [CompleteSpace B]
  [T2Space B]
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)

/-- **Series with central coefficients.** For a continuous homomorphism `c` from the coordinate
algebra to the center of `B` and elements `m (i,j)` of `B` which tend to zero as `j → -∞`, the
semilinear map `∑ f_(i,j) dq_(i,j) ↦ ∑ c (f_(i,j)) * m (i,j)`. -/
def centerLift (m : ι × ℤ → B) (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) :
    CompletedDifferential ι k →ₛₗ[((Subalgebra.center k B).val.comp c :
      LaurentCoordinateAlgebra ι k →+* B)] B :=
  lift _ (fun _ hU ↦ exists_nat_forall_center_mul_mem hc hU) m hm

variable {m : ι × ℤ → B} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))

theorem hasSum_centerLift (ξ : CompletedDifferential ι k) :
    HasSum (fun p ↦ (c (coeff p ξ) : B) * m p) (centerLift c hc m hm ξ) :=
  hasSum_lift _ hm ξ

theorem continuous_centerLift : Continuous (centerLift c hc m hm) :=
  continuous_lift _ hm

variable [ContinuousConstSMul k B] {δ : ι × ℤ → continuousDerivationLieAlgebra k B}
  (hδ : ∀ b, Tendsto (fun y : (ι × ℤ) × B ↦ ((δ y.1 : derivationLieAlgebra k B) : Module.End k B)
    y.2) (comap Prod.snd atBot ×ˢ 𝓝 b) (𝓝 0))

include hδ in
omit [IsLinearTopology B B] [CompleteSpace B] [T2Space B] in
private theorem tendsto_apply (b : B) :
    Tendsto (fun p ↦ ((δ p : derivationLieAlgebra k B) : Module.End k B) b)
      (comap Prod.snd atBot) (𝓝 0) :=
  (hδ b).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The value `D_ξ (b) = ∑ c (f_(i,j)) * δ (i,j) b` for `ξ = ∑ f_(i,j) dq_(i,j)`, as a linear map in
`b`. -/
private def toEnd (ξ : CompletedDifferential ι k) : Module.End k B where
  toFun b := centerLift c hc _ (tendsto_apply hδ b) ξ
  map_add' a b := (hasSum_centerLift c hc _ ξ).unique <| by
    simpa only [map_add, mul_add] using
      (hasSum_centerLift c hc (tendsto_apply hδ a) ξ).add
        (hasSum_centerLift c hc (tendsto_apply hδ b) ξ)
  map_smul' r b := (hasSum_centerLift c hc _ ξ).unique <| by
    simpa only [map_smul, mul_smul_comm, RingHom.id_apply] using
      (hasSum_centerLift c hc (tendsto_apply hδ b) ξ).const_smul r

private theorem hasSum_toEnd (ξ : CompletedDifferential ι k) (b : B) :
    HasSum (fun p ↦ (c (coeff p ξ) : B) *
      ((δ p : derivationLieAlgebra k B) : Module.End k B) b) (toEnd c hc hδ ξ b) :=
  hasSum_centerLift c hc (tendsto_apply hδ b) ξ

private theorem continuous_toEnd (ξ : CompletedDifferential ι k) :
    Continuous (toEnd c hc hδ ξ) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (IsLinearTopology.hasBasis_open_submodule B).tendsto_right_iff]
  intro U hU
  obtain ⟨N₁, h₁⟩ := exists_nat_forall_center_mul_mem hc (hU.mem_nhds U.zero_mem)
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_prod_iff.1 (hδ 0 (hU.mem_nhds U.zero_mem))
  obtain ⟨N₂, -, h₂⟩ := hasBasis_comap_snd_atBot.mem_iff.1 hS
  -- only finitely many terms are not controlled by the coefficient or by the index
  have hfin := finite_setOf_proj_coeff_ne_zero ξ (max N₁ N₂)
  have hnhds : ∀ᶠ b in 𝓝 (0 : B), ∀ p ∈ {p : ι × ℤ | -((max N₁ N₂ : ℕ) : ℤ) ≤ p.2 ∧
      proj (max N₁ N₂) (coeff p ξ) ≠ 0},
        ((δ p : derivationLieAlgebra k B) : Module.End k B) b ∈ U :=
    (eventually_all_finite hfin).2 fun p _ ↦
      (continuousDerivationLieAlgebra.continuous (δ p)).tendsto' 0 0 (map_zero _)
        (hU.mem_nhds U.zero_mem)
  filter_upwards [hnhds, hV] with b hb hbV
  refine (U.toAddSubgroup.isClosed_of_isOpen hU).mem_of_tendsto (hasSum_toEnd c hc hδ ξ b)
    (Eventually.of_forall fun s ↦ U.sum_mem fun p _ ↦ ?_)
  by_cases hp : -((max N₁ N₂ : ℕ) : ℤ) ≤ p.2
  · by_cases hpξ : proj (max N₁ N₂) (coeff p ξ) = 0
    · exact h₁ _ (proj_eq_zero_of_le (le_max_left _ _) hpξ) _
    · exact U.smul_mem _ (hb p ⟨hp, hpξ⟩)
  · refine U.smul_mem _ (hSV (Set.mk_mem_prod (h₂ ?_) hbV))
    simp only [Set.mem_ofPred_eq]
    omega

variable [SeparatelyContinuousMul B]

private theorem toEnd_mem (ξ : CompletedDifferential ι k) :
    toEnd c hc hδ ξ ∈ derivationLieAlgebra k B := by
  refine mem_derivationLieAlgebra.2 fun a b ↦ (hasSum_toEnd c hc hδ ξ _).unique ?_
  have ha := (hasSum_toEnd c hc hδ ξ a).map (AddMonoidHom.mulRight b) (continuous_mul_const b)
  have hb := (hasSum_toEnd c hc hδ ξ b).map (AddMonoidHom.mulLeft a) (continuous_const_mul a)
  refine (ha.add hb).congr_fun fun p ↦ ?_
  have hac := Subalgebra.mem_center_iff.1 (c (coeff p ξ)).property a
  simp only [mem_derivationLieAlgebra.1 (δ p).val.property a b, mul_add, ← mul_assoc, ← hac,
    Function.comp_apply, AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft]

/-- **The derivation attached to a continuous differential.** Let `c` be a continuous homomorphism
from the coordinate algebra to the center of `B`, and let `δ (i,j)` be continuous derivations of `B`
which tend to zero as `j → -∞`, locally uniformly on `B`. The differential `∑ f_(i,j) dq_(i,j)` is
sent to the continuous derivation `b ↦ ∑ c (f_(i,j)) * δ (i,j) b`. -/
def toDerivation : CompletedDifferential ι k →ₛₗ[(c : LaurentCoordinateAlgebra ι k →+*
    Subalgebra.center k B)] continuousDerivationLieAlgebra k B where
  toFun ξ := ⟨⟨toEnd c hc hδ ξ, toEnd_mem c hc hδ ξ⟩,
    mem_continuousDerivationLieAlgebra.2 (continuous_toEnd c hc hδ ξ)⟩
  map_add' ξ η := continuousDerivationLieAlgebra.ext fun b ↦
    map_add (centerLift c hc _ (tendsto_apply hδ b)) ξ η
  map_smul' f ξ := continuousDerivationLieAlgebra.ext fun b ↦
    map_smulₛₗ (centerLift c hc _ (tendsto_apply hδ b)) f ξ

/-- The value of the derivation `D_ξ` is the sum of the series `∑ c (f_(i,j)) * δ (i,j) b`. -/
theorem hasSum_toDerivation_apply (ξ : CompletedDifferential ι k) (b : B) :
    HasSum (fun p ↦ (c (coeff p ξ) : B) * ((δ p : derivationLieAlgebra k B) : Module.End k B) b)
      (((toDerivation c hc hδ ξ : derivationLieAlgebra k B) : Module.End k B) b) :=
  hasSum_toEnd c hc hδ ξ b

/-- The derivation `D_ξ` depends continuously on `ξ`, for the topology of pointwise convergence. -/
theorem continuous_toDerivation : Continuous (toDerivation c hc hδ) :=
  continuousDerivationLieAlgebra.continuous_iff.2 fun b ↦
    continuous_centerLift c hc (tendsto_apply hδ b)

/-- The derivation attached to `dq_(i,j)` is `δ (i,j)`. -/
@[simp]
theorem toDerivation_d_coord (i : ι) (j : ℤ) :
    toDerivation c hc hδ (d ι k (coord i j)) = δ (i, j) :=
  continuousDerivationLieAlgebra.ext fun b ↦ lift_d_coord _ (tendsto_apply hδ b) i j

end CompletedDifferential

end TauCeti.LaurentCoordinateAlgebra
