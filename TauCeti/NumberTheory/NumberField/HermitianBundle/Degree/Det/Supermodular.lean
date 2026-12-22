/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Map

import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Quotient

/-!
# Supermodularity of the degree

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K`, and let `F`, `G` be submodules of `E` with the
restricted metrics such that `F ⧸ (F ⊓ G)` is torsion-free. Then

`deg^(F) + deg^(G) ≤ deg^(F ⊓ G) + deg^(F ⊔ G)`.

The map `F ⧸ (F ⊓ G) → (F ⊔ G) ⧸ G` induced by the inclusion is bijective, and its norm at every
complex embedding is at most one, because the quotient norm is the least norm of a lift. So the
degree does not decrease along it, and the degree is additive on both quotients.

The hypothesis holds when `E ⧸ G` is torsion-free (`Submodule.isTorsionFree_quotient_comap`). The
sub-bundle attached to a sum of two subspaces of `K ⊗ E` is in general larger than the sum of the
two sub-bundles, but of the same rank; `TauCeti.HermitianBundle.degree_ofSubmodule_add_le_of_sup_le`
is the inequality for this larger sub-bundle. It is the supermodularity that a
`TauCeti.RankDegree` on the subspaces of `K ⊗ E` needs.

## Main results

* `TauCeti.HermitianBundle.degree_ofSubmodule_add_le`: supermodularity of the degree.
* `TauCeti.HermitianBundle.degree_ofSubmodule_add_le_of_sup_le`,
  `TauCeti.HermitianBundle.normalizedDegree_ofSubmodule_add_le_of_sup_le`: the form with a submodule
  `H ≥ F ⊔ G` of the same rank as `F ⊔ G`, for the degree and for the normalized degree.

## References

* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), Prop. 4.23, p. 61.
* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
-/

public section

open NumberField

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-- For submodules `F` and `G` of `Ē`, the submodule `G ⊓ F` has the same degree as a sub-bundle of
the sub-bundle on `F` and as a sub-bundle of `Ē`. -/
theorem degree_ofSubmodule_submoduleOf (F G : Submodule (𝓞 K) Ē) :
    ((Ē.ofSubmodule F).ofSubmodule (G.submoduleOf F)).degree =
      (Ē.ofSubmodule (G ⊓ F)).degree := by
  rw [(Ē.isometryEquivOfSubmoduleMap F (G.submoduleOf F)).degree_eq,
    Submodule.map_subtype_submoduleOf]

/-- **Supermodularity of the degree**: if `F ⧸ (F ⊓ G)` is torsion-free, then
`deg^(F) + deg^(G) ≤ deg^(F ⊓ G) + deg^(F ⊔ G)`. -/
theorem degree_ofSubmodule_add_le (F G : Submodule (𝓞 K) Ē)
    [htf : Module.IsTorsionFree (𝓞 K) (F ⧸ G.submoduleOf F)] :
    (Ē.ofSubmodule F).degree + (Ē.ofSubmodule G).degree ≤
      (Ē.ofSubmodule (F ⊓ G)).degree + (Ē.ofSubmodule (F ⊔ G)).degree := by
  let φ : (F ⧸ G.submoduleOf F) →ₗ[𝓞 K] (↥(F ⊔ G) ⧸ G.submoduleOf (F ⊔ G)) :=
    (G.submoduleOf F).mapQ (G.submoduleOf (F ⊔ G)) (Submodule.inclusion le_sup_left) le_rfl
  have hinj : Function.Injective φ := (Submodule.mapQ_injective_iff _ _ _ _).2 le_rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, (Submodule.Quotient.eq _).2 ?_⟩
    simpa using hz
  let e := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  -- The two submodules and the two conditions, for the carriers of the sub-bundles.
  let N₁ : Submodule (𝓞 K) (Ē.ofSubmodule F) := G.submoduleOf F
  let N₂ : Submodule (𝓞 K) (Ē.ofSubmodule (F ⊔ G)) := G.submoduleOf (F ⊔ G)
  have htf₁ : Module.IsTorsionFree (𝓞 K) (Ē.ofSubmodule F ⧸ N₁) := htf
  have htf₂ : Module.IsTorsionFree (𝓞 K) (Ē.ofSubmodule (F ⊔ G) ⧸ N₂) :=
    e.symm.injective.moduleIsTorsionFree _ (map_smul _)
  have hr : ((Ē.ofSubmodule F).quotient N₁).rank = ((Ē.ofSubmodule (F ⊔ G)).quotient N₂).rank := by
    rw [rank_def, rank_def]
    exact e.finrank_eq
  have hφ : ((Ē.ofSubmodule F).quotient N₁).degree ≤
      ((Ē.ofSubmodule (F ⊔ G)).quotient N₂).degree :=
    degree_le_degree_of_injective (Ē := (Ē.ofSubmodule F).quotient N₁)
      (F := (Ē.ofSubmodule (F ⊔ G)).quotient N₂) φ hinj hr fun σ u ↦
        ((Ē.ofSubmodule F).metric.norm_quotient_baseChange_mapQ_le (C := 1)
          (g := (Ē.ofSubmodule (F ⊔ G)).metric) (N := N₁) (N' := N₂)
          (Submodule.inclusion le_sup_left) le_rfl
          (fun u ↦ ((Ē.norm_ofSubmodule_baseChange_inclusion le_sup_left σ u).trans
            (one_mul _).symm).le) u).trans_eq (one_mul _)
  have hF := (Ē.ofSubmodule F).degree_eq_add N₁
  have hG := (Ē.ofSubmodule (F ⊔ G)).degree_eq_add N₂
  rw [Ē.degree_ofSubmodule_submoduleOf F G, inf_comm] at hF
  rw [Ē.degree_ofSubmodule_submoduleOf (F ⊔ G) G, inf_eq_left.2 le_sup_right] at hG
  linarith

/-- **Supermodularity of the degree for saturated sums**: if `F ⧸ (F ⊓ G)` is torsion-free and `H`
contains `F ⊔ G` and has the same rank, then `deg^(F) + deg^(G) ≤ deg^(F ⊓ G) + deg^(H)`. For the
saturated submodules `F` and `G` of two subspaces `V` and `W` of `K ⊗ E`, one takes for `H` the
saturated submodule of `V + W`. -/
theorem degree_ofSubmodule_add_le_of_sup_le {F G H : Submodule (𝓞 K) Ē}
    [Module.IsTorsionFree (𝓞 K) (F ⧸ G.submoduleOf F)] (hH : F ⊔ G ≤ H)
    (hr : (Ē.ofSubmodule (F ⊔ G)).rank = (Ē.ofSubmodule H).rank) :
    (Ē.ofSubmodule F).degree + (Ē.ofSubmodule G).degree ≤
      (Ē.ofSubmodule (F ⊓ G)).degree + (Ē.ofSubmodule H).degree :=
  (Ē.degree_ofSubmodule_add_le F G).trans
    (add_le_add_right (Ē.degree_ofSubmodule_le_of_le hH hr) _)

/-- Supermodularity of the normalized degree for saturated sums: if `F ⧸ (F ⊓ G)` is torsion-free
and `H` contains `F ⊔ G` and has the same rank, then the normalized degrees of `F` and `G` add up to
at most those of `F ⊓ G` and `H`. -/
theorem normalizedDegree_ofSubmodule_add_le_of_sup_le {F G H : Submodule (𝓞 K) Ē}
    [Module.IsTorsionFree (𝓞 K) (F ⧸ G.submoduleOf F)] (hH : F ⊔ G ≤ H)
    (hr : (Ē.ofSubmodule (F ⊔ G)).rank = (Ē.ofSubmodule H).rank) :
    (Ē.ofSubmodule F).normalizedDegree + (Ē.ofSubmodule G).normalizedDegree ≤
      (Ē.ofSubmodule (F ⊓ G)).normalizedDegree + (Ē.ofSubmodule H).normalizedDegree := by
  simp only [normalizedDegree_def, ← add_div]
  exact div_le_div_of_nonneg_right (Ē.degree_ofSubmodule_add_le_of_sup_le hH hr) (Nat.cast_nonneg _)

end TauCeti.HermitianBundle
