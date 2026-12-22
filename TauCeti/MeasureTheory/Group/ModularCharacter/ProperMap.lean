/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# The modular character under proper quotients

Let `f : G →* H` be a continuous, surjective and proper homomorphism of locally compact groups, for
instance the quotient of `G` by a compact normal subgroup. The image under `f` of a Haar measure of
`G` is a Haar measure of `H`, and comparing right translations of the two measures shows that
`Δ_H (f g) = Δ_G g`: the modular character of `G` is the pullback of that of `H`. So `G` is
unimodular if and only if `H` is.

## Main results

* `MonoidHom.modularCharacter_apply_of_isProperMap`: `Δ_H (f g) = Δ_G g` for a surjective proper
  homomorphism `f : G →* H`.
* `MonoidHom.modularCharacter_eq_one_iff_of_isProperMap`: `G` is unimodular if and only if `H` is.
* `QuotientGroup.modularCharacter_mk_of_isCompact`: the case of the quotient by a compact normal
  subgroup.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace MonoidHom

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

/-- **The modular character is compatible with proper quotients.** For a surjective proper
homomorphism `f : G →* H` of locally compact groups, `Δ_H (f g) = Δ_G g`. -/
theorem modularCharacter_apply_of_isProperMap (f : G →* H) (hf : IsProperMap f)
    (hsurj : Function.Surjective f) (g : G) :
    modularCharacter (f g) = modularCharacter g := by
  borelize G
  borelize H
  -- The image `ν` of a Haar measure `μ` of `G` is a Haar measure of `H`.
  let μ : Measure G := haar
  have hν : (μ.map f).IsHaarMeasure :=
    isHaarMeasure_map μ f hf.continuous hsurj <|
      (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun K hK ↦
        ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun _ hx ↦ hx⟩
  -- Compute both characters with a test function `φ` on `H` and its pullback `φ ∘ f`.
  obtain ⟨φ, hφc, hφn, hφ1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hφi : ∫ y, φ y ∂(μ.map f) ≠ 0 :=
    (φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc hφn hφ1).ne'
  have hmap {ψ : H → ℝ} (hψ : Continuous ψ) : ∫ y, ψ y ∂(μ.map f) = ∫ x, ψ (f x) ∂μ :=
    integral_map hf.continuous.aemeasurable hψ.aestronglyMeasurable
  have hφfc : HasCompactSupport (φ ∘ f) :=
    HasCompactSupport.of_support_subset_isCompact (hf.isCompact_preimage hφc)
      fun x hx ↦ subset_tsupport _ hx
  refine NNReal.coe_injective ?_
  rw [TauCeti.modularCharacter_eq_integral_div φ.continuous hφc hφi (f g),
    TauCeti.modularCharacter_eq_integral_div (μ := μ) (f := φ ∘ f)
      (φ.continuous.comp hf.continuous) hφfc
      (by rw [hmap φ.continuous] at hφi; exact hφi) g,
    hmap φ.continuous, hmap (ψ := fun y ↦ φ (y * f g))
      (φ.continuous.comp (continuous_mul_const (f g)))]
  simp only [Function.comp_apply, map_mul]

/-- For a surjective proper homomorphism `f : G →* H` of locally compact groups, `G` is unimodular
if and only if `H` is. -/
theorem modularCharacter_eq_one_iff_of_isProperMap (f : G →* H) (hf : IsProperMap f)
    (hsurj : Function.Surjective f) :
    (modularCharacter : G →* ℝ≥0) = 1 ↔ (modularCharacter : H →* ℝ≥0) = 1 := by
  simp only [MonoidHom.ext_iff, hsurj.forall, f.modularCharacter_apply_of_isProperMap hf hsurj,
    one_apply]

end MonoidHom

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]

/-- The modular character of the quotient of a locally compact group by a compact normal subgroup
is that of the group: `Δ_{G ⧸ N} [g] = Δ_G g`. -/
theorem modularCharacter_mk_of_isCompact (hN : IsCompact (N : Set G)) (g : G) :
    modularCharacter (g : G ⧸ N) = modularCharacter g :=
  (mk' N).modularCharacter_apply_of_isProperMap (isProperMap_mk_of_isCompact hN)
    (mk'_surjective N) g

/-- The quotient of a locally compact group by a compact normal subgroup is unimodular if and only
if the group is. -/
theorem modularCharacter_eq_one_iff_of_isCompact (hN : IsCompact (N : Set G)) :
    (modularCharacter : G ⧸ N →* ℝ≥0) = 1 ↔ (modularCharacter : G →* ℝ≥0) = 1 :=
  ((mk' N).modularCharacter_eq_one_iff_of_isProperMap (isProperMap_mk_of_isCompact hN)
    (mk'_surjective N)).symm

end QuotientGroup
