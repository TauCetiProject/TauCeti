/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.DirectSum
public import TauCeti.LowDimTopology.Heegaard.AddBasepoint.Summand
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Summand
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Summand
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
import Mathlib.Algebra.BigOperators.Field

/-!
# The `ε`-class summands of the hat homology and the two stabilizations

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`,
whose hat differential squares to zero, so that its hat homology
`\widetilde{HF}(H)` (`TauCeti.HeegaardRegionSystem.hatHomology`) is defined. The generators fall
into `ε`-classes (`TauCeti.HeegaardRegionSystem.EpsilonClass`), the classes of generators joined
by domains; on an actual diagram these are the spin^c structures represented by generators. The
hat differential counts domains, so it commutes with the projection of a chain onto the
generators of one class (`TauCeti.HeegaardRegionSystem.hatDifferential_filter`). This file passes
that splitting to the hat homology and shows that the two stabilizations of Ozsváth, Stipsicz and
Szabó respect it class by class.

* **The summands.** The projections of chains induce projections of `\widetilde{HF}(H)`
  (`TauCeti.HeegaardRegionSystem.hatHomologyProjection`), which are idempotent, pairwise
  orthogonal and add up to the identity. Their images are the summands `\widetilde{HF}(H, c)`
  (`TauCeti.HeegaardRegionSystem.hatHomologySummand`), consisting of the classes of the cycles
  supported on `c`, and `\widetilde{HF}(H)` is their internal direct sum
  (`TauCeti.HeegaardRegionSystem.isInternal_hatHomologySummand`). When the hat differential
  vanishes, the summand of `c` has one dimension for each generator of `c`
  (`TauCeti.HeegaardRegionSystem.finrank_hatHomologySummand_of_hatDifferential_eq_zero`).
* **Type `g`.** Stabilization identifies the `ε`-classes of the two diagrams
  (`TauCeti.HeegaardRegionSystem.stabilizeEpsilonClassEquiv`), and the identification of hat
  homologies `TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` carries the summand of each
  class onto the summand of the corresponding class
  (`TauCeti.HeegaardRegionSystem.hatHomologySummandStabilizeEquiv`).
* **Type `b`.** Adding a basepoint in a region containing one identifies the `ε`-classes
  (`TauCeti.HeegaardRegionSystem.addBasepointEpsilonClassEquiv`), the generators `(x, 0)` and
  `(x, 1)` lying in the class of `x`. The identification
  `\widetilde{HF}(H') ≅ \widetilde{HF}(H) ⊗ W` of
  `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`, with `W = 𝔽₂ × 𝔽₂`, therefore
  intertwines the projections of corresponding classes, and restricts to
  `\widetilde{HF}(H', c) ≅ \widetilde{HF}(H, c) ⊗ W` on each summand
  (`TauCeti.HeegaardRegionSystem.hatHomologySummandAddBasepointEquiv`). So adding a basepoint
  doubles the dimension of every summand, not merely of the whole homology.
* **Stable classes.** The stable class of the summand of `c` with the number of basepoints
  (`TauCeti.HeegaardRegionSystem.hatSummandStableClass`) is therefore unchanged by both
  stabilizations, and these classes add up to the stable hat invariant
  `TauCeti.HeegaardRegionSystem.hatStableClass`
  (`TauCeti.HeegaardRegionSystem.sum_hatSummandStableClass`).

For the genus-one diagram of `L(p, q)` each of the `p` summands has dimension one, and after adding
a basepoint each has dimension two. For `p = 1` this is the twice-pointed diagram of `S³`, whose
single summand has rank `2 = 1 · dim W`.

As in `TauCeti.LowDimTopology.Heegaard.StableInvariant`, the complexes count domains, no niceness
is assumed, and `∂ ∘ ∂ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hatHomologyProjection`: the projection of `\widetilde{HF}(H)`
  onto the summand of an `ε`-class.
* `TauCeti.HeegaardRegionSystem.hatHomologySummand`: the summand `\widetilde{HF}(H, c)`.
* `TauCeti.HeegaardRegionSystem.hatHomologySummandStabilizeEquiv`: the identification of the
  summands of corresponding classes under stabilization.
* `TauCeti.HeegaardRegionSystem.hatHomologySummandAddBasepointEquiv`: the identification
  `\widetilde{HF}(H', c) ≅ \widetilde{HF}(H, c) ⊗ W` after adding a basepoint.
* `TauCeti.HeegaardRegionSystem.hatSummandStableClass`: the stable class of the summand of `c`.

## Main results

* `TauCeti.HeegaardRegionSystem.isInternal_hatHomologySummand`: `\widetilde{HF}(H)` is the
  internal direct sum of its summands over the `ε`-classes.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomology_eq_sum`: its dimension is the sum of the
  dimensions of the summands.
* `TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv_hatHomologyProjection` and
  `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv_hatHomologyProjection`: the
  identifications of hat homologies under the two stabilizations intertwine the projections.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomologySummand_addBasepoint`: adding a basepoint
  doubles the dimension of each summand.
* `TauCeti.HeegaardRegionSystem.hatSummandStableClass_stabilize` and
  `TauCeti.HeegaardRegionSystem.hatSummandStableClass_addBasepoint`: the stable class of each
  summand is unchanged by the two stabilizations.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomologySummand_lensSpace` and
  `TauCeti.HeegaardRegionSystem.finrank_hatHomologySummand_addBasepoint_lensSpace`: the summands of
  the genus-one diagram of a lens space, before and after adding a basepoint.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the splitting of the chain
  complexes along spin^c structures).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definitions 1.1 and 6.13 (the stable class) and §7 (the stabilizations of types `g` and `b`).
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {χ : Region → ℤ}

section Projection

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [DecidableEq H.EpsilonClass]

/-- The projection of `CF̂` onto the summand of an `ε`-class commutes with the hat
differential. -/
theorem epsilonProjection_comp_hatDifferential (c : H.EpsilonClass) :
    H.epsilonProjection (ZMod 2) (ZMod 2) c ∘ₗ H.hatDifferential χ =
      H.hatDifferential χ ∘ₗ H.epsilonProjection (ZMod 2) (ZMod 2) c :=
  LinearMap.ext fun v => by simp [hatDifferential_filter]

variable (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)

/-- The projection of the hat homology `\widetilde{HF}(H)` onto the summand of the `ε`-class `c`,
induced by the projection of `CF̂`. -/
noncomputable def hatHomologyProjection (c : H.EpsilonClass) :
    H.hatHomology χ hd →ₗ[ZMod 2] H.hatHomology χ hd :=
  LinearMap.homologyMap (H.epsilonProjection (ZMod 2) (ZMod 2) c) hd hd
    (epsilonProjection_comp_hatDifferential c)

/-- The projection of `\widetilde{HF}(H)` sends the class of a cycle to the class of its
projection. -/
@[simp]
theorem hatHomologyProjection_mk (c : H.EpsilonClass) (z : LinearMap.ker (H.hatDifferential χ)) :
    H.hatHomologyProjection hd c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.epsilonProjection (ZMod 2) (ZMod 2) c z,
        LinearMap.map_mem_ker_of_comp_eq _ (epsilonProjection_comp_hatDifferential c)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- The projection of `\widetilde{HF}(H)` sends the class of a cycle to the class of its
projection, stated on `LinearMap.homologyπ`. -/
theorem hatHomologyProjection_homologyπ (c : H.EpsilonClass)
    (z : LinearMap.ker (H.hatDifferential χ)) :
    H.hatHomologyProjection hd c ((H.hatDifferential χ).homologyπ hd z) =
      (H.hatDifferential χ).homologyπ hd
        ⟨H.epsilonProjection (ZMod 2) (ZMod 2) c z, LinearMap.map_mem_ker_of_comp_eq _
          (epsilonProjection_comp_hatDifferential c) z.property⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ z.property

/-- The projections of `\widetilde{HF}(H)` are idempotent. -/
@[simp]
theorem hatHomologyProjection_hatHomologyProjection (c : H.EpsilonClass)
    (a : H.hatHomology χ hd) :
    H.hatHomologyProjection hd c (H.hatHomologyProjection hd c a) =
      H.hatHomologyProjection hd c a :=
  LinearMap.homologyMap_homologyMap_of_comp_eq
    (LinearMap.ext (epsilonProjection_epsilonProjection c)) a

/-- The projections of `\widetilde{HF}(H)` onto the summands of distinct classes are
orthogonal. -/
theorem hatHomologyProjection_hatHomologyProjection_of_ne {c d : H.EpsilonClass} (h : c ≠ d)
    (a : H.hatHomology χ hd) :
    H.hatHomologyProjection hd c (H.hatHomologyProjection hd d a) = 0 :=
  LinearMap.homologyMap_homologyMap_of_comp_eq_zero
    (LinearMap.ext (epsilonProjection_epsilonProjection_of_ne h)) a

/-- The projections of `\widetilde{HF}(H)` add up to the identity. -/
theorem sum_hatHomologyProjection [Fintype H.EpsilonClass] (a : H.hatHomology χ hd) :
    ∑ c, H.hatHomologyProjection hd c a = a :=
  LinearMap.sum_homologyMap_apply_of_sum_eq_id
    (p := H.epsilonProjection (ZMod 2) (ZMod 2))
    (hp := epsilonProjection_comp_hatDifferential) _ sum_epsilonProjection_eq_id a

/-- The **summand `\widetilde{HF}(H, c)`** of the hat homology of the `ε`-class `c`: the image of
the projection onto it, which consists of the classes of the cycles of `CF̂` supported on `c`.
For an actual nice diagram and the spin^c structure `s` of `c`, it is the summand of `s` in the
hat homology of the multipointed diagram. -/
noncomputable def hatHomologySummand (c : H.EpsilonClass) :
    Submodule (ZMod 2) (H.hatHomology χ hd) :=
  LinearMap.range (H.hatHomologyProjection hd c)

/-- The projection of `\widetilde{HF}(H)` onto the summand of `c` lands in
`\widetilde{HF}(H, c)`. -/
theorem hatHomologyProjection_mem_hatHomologySummand (c : H.EpsilonClass)
    (a : H.hatHomology χ hd) : H.hatHomologyProjection hd c a ∈ H.hatHomologySummand hd c :=
  LinearMap.mem_range_self _ a

variable {hd} in
/-- A class lies in the summand `\widetilde{HF}(H, c)` exactly when the projection onto it fixes
the class. -/
theorem mem_hatHomologySummand_iff {c : H.EpsilonClass} {a : H.hatHomology χ hd} :
    a ∈ H.hatHomologySummand hd c ↔ H.hatHomologyProjection hd c a = a :=
  ⟨by rintro ⟨a, rfl⟩; exact hatHomologyProjection_hatHomologyProjection hd c a,
    fun h => ⟨a, h⟩⟩

variable {hd} in
/-- A class lies in the summand `\widetilde{HF}(H, c)` exactly when it is the class of a cycle of
`CF̂` supported on `c`. -/
theorem mem_hatHomologySummand_iff_exists {c : H.EpsilonClass} {a : H.hatHomology χ hd} :
    a ∈ H.hatHomologySummand hd c ↔ ∃ z : LinearMap.ker (H.hatDifferential χ),
      H.epsilonProjection (ZMod 2) (ZMod 2) c z = z ∧
        (H.hatDifferential χ).homologyπ hd z = a :=
  LinearMap.mem_range_homologyMap_iff_exists
    (LinearMap.ext (epsilonProjection_epsilonProjection c))

variable {hd} in
/-- The class of a cycle of `CF̂` supported on `c` lies in the summand `\widetilde{HF}(H, c)`. -/
theorem homologyπ_mem_hatHomologySummand {c : H.EpsilonClass}
    {z : LinearMap.ker (H.hatDifferential χ)}
    (hz : H.epsilonProjection (ZMod 2) (ZMod 2) c z = z) :
    (H.hatDifferential χ).homologyπ hd z ∈ H.hatHomologySummand hd c :=
  mem_hatHomologySummand_iff_exists.mpr ⟨z, hz, rfl⟩

/-- **The splitting of `\widetilde{HF}` along `ε`-classes.** The hat homology is the internal
direct sum of its summands over the `ε`-classes. -/
theorem isInternal_hatHomologySummand : DirectSum.IsInternal (H.hatHomologySummand hd) := by
  have := Fintype.ofFinite H.EpsilonClass
  exact LinearMap.isInternal_range_homologyMap Finset.univ
    (fun c => LinearMap.ext (epsilonProjection_epsilonProjection c))
    (fun _ _ h => LinearMap.ext (epsilonProjection_epsilonProjection_of_ne h))
    sum_epsilonProjection_eq_id

/-- The dimension of the hat homology is the sum of the dimensions of its summands over the
`ε`-classes. -/
theorem finrank_hatHomology_eq_sum [Fintype H.EpsilonClass] :
    finrank (ZMod 2) (H.hatHomology χ hd) =
      ∑ c, finrank (ZMod 2) (H.hatHomologySummand hd c) :=
  finrank_eq_sum_finrank_of_isInternal (H.isInternal_hatHomologySummand hd)

/-- **The summands when the hat differential vanishes.** Then the hat homology is the chain group,
and the summand of `c` has one dimension for each generator of `c`. -/
theorem finrank_hatHomologySummand_of_hatDifferential_eq_zero (h : H.hatDifferential χ = 0)
    (c : H.EpsilonClass) :
    finrank (ZMod 2) (H.hatHomologySummand hd c) = Nat.card {x // H.epsilonClass x = c} := by
  set e := (H.hatDifferential χ).homologyEquivOfEqZero hd h
  have he : e.toLinearMap ∘ₗ H.hatHomologyProjection hd c =
      H.epsilonProjection (ZMod 2) (ZMod 2) c ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    simp [e, LinearMap.homologyEquivOfEqZero_mk]
  have hmap : (H.hatHomologySummand hd c).map e.toLinearMap = H.epsilonSummand (ZMod 2) c := by
    rw [hatHomologySummand, ← LinearMap.range_comp, he,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e), range_epsilonProjection]
  rw [(e.ofSubmodules _ _ hmap).finrank_eq, epsilonSummand_eq_supported,
    (Finsupp.supportedEquivFinsupp _).finrank_eq, finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    Set.coe_ofPred]

end Projection

section Stabilize

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region)
  [DecidableEq H.EpsilonClass] [DecidableEq (H.stabilize r₀).EpsilonClass]
  (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)

/-- **Stabilization intertwines the projections onto the summands.** The identification of hat
homologies under stabilization carries the projection onto the summand of `c` to the projection
onto the summand of the corresponding class of the stabilized diagram. -/
theorem hatHomologyStabilizeEquiv_hatHomologyProjection (c : H.EpsilonClass)
    (a : H.hatHomology χ hd) :
    H.hatHomologyStabilizeEquiv r₀ hd (H.hatHomologyProjection hd c a) =
      (H.stabilize r₀).hatHomologyProjection
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd) (H.stabilizeEpsilonClassEquiv r₀ c)
        (H.hatHomologyStabilizeEquiv r₀ hd a) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  simp only [hatHomologyProjection_mk, hatHomologyStabilizeEquiv_mk]
  exact congrArg _ (Subtype.ext
    (H.epsilonProjection_stabilizeChainEquiv (R := ZMod 2) (S := ZMod 2) r₀ c z).symm)

/-- The identification of hat homologies under stabilization carries the summand of each
`ε`-class onto the summand of the corresponding class. -/
theorem map_hatHomologyStabilizeEquiv_hatHomologySummand (c : H.EpsilonClass) :
    (H.hatHomologySummand hd c).map (H.hatHomologyStabilizeEquiv r₀ hd).toLinearMap =
      (H.stabilize r₀).hatHomologySummand (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) := by
  have h : (H.hatHomologyStabilizeEquiv r₀ hd).toLinearMap ∘ₗ H.hatHomologyProjection hd c =
      (H.stabilize r₀).hatHomologyProjection
          (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)
          (H.stabilizeEpsilonClassEquiv r₀ c) ∘ₗ
        (H.hatHomologyStabilizeEquiv r₀ hd).toLinearMap :=
    LinearMap.ext (H.hatHomologyStabilizeEquiv_hatHomologyProjection r₀ hd c)
  rw [hatHomologySummand, ← LinearMap.range_comp, h,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), hatHomologySummand]

/-- **Stabilization does not change the summands of the hat homology**: the identification
`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` restricts to an identification of the
summand of each `ε`-class with the summand of the corresponding class of the stabilized
diagram. -/
noncomputable def hatHomologySummandStabilizeEquiv (c : H.EpsilonClass) :
    H.hatHomologySummand hd c ≃ₗ[ZMod 2]
      (H.stabilize r₀).hatHomologySummand (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) :=
  (H.hatHomologyStabilizeEquiv r₀ hd).ofSubmodules _ _
    (H.map_hatHomologyStabilizeEquiv_hatHomologySummand r₀ hd c)

/-- The identification of summands under stabilization is the restriction of
`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv`. -/
@[simp]
theorem coe_hatHomologySummandStabilizeEquiv_apply (c : H.EpsilonClass)
    (a : H.hatHomologySummand hd c) :
    (H.hatHomologySummandStabilizeEquiv r₀ hd c a : (H.stabilize r₀).hatHomology
        (stabilizeEuler χ r₀) (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)) =
      H.hatHomologyStabilizeEquiv r₀ hd a :=
  (rfl)

/-- Stabilization does not change the dimension of the summand of an `ε`-class. -/
theorem finrank_hatHomologySummand_stabilize (c : H.EpsilonClass) :
    finrank (ZMod 2) ((H.stabilize r₀).hatHomologySummand
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c)) =
      finrank (ZMod 2) (H.hatHomologySummand hd c) :=
  (H.hatHomologySummandStabilizeEquiv r₀ hd c).finrank_eq.symm

end Stabilize

section AddBasepoint

variable {r₀ : Region}

variable (r₀) in
/-- The generator `(x, k)` of the diagram with an added basepoint lies in the class corresponding
to `c` exactly when `x` lies in `c`. -/
theorem epsilonClass_addBasepointGenerator_eq_addBasepointEpsilonClassEquiv_iff {x : H.Generator}
    {k : Fin 2} {c : H.EpsilonClass} :
    (H.addBasepoint r₀).epsilonClass (H.addBasepointGenerator r₀ x k) =
        H.addBasepointEpsilonClassEquiv r₀ c ↔ H.epsilonClass x = c := by
  rw [← H.addBasepointEpsilonClassEquiv_epsilonClass r₀ x k, Equiv.apply_eq_iff_eq]

variable [DecidableEq H.EpsilonClass] [DecidableEq (H.addBasepoint r₀).EpsilonClass]

variable (r₀) in
/-- Under `TauCeti.HeegaardRegionSystem.addBasepointProdEquiv`, the projection of the chains of
the diagram with an added basepoint onto the summand of the class corresponding to `c` is the
projection onto the summand of `c` tensored with the identity of `W`. -/
theorem addBasepointProdEquiv_comp_epsilonProjection (c : H.EpsilonClass) :
    (H.addBasepointProdEquiv r₀).toLinearMap ∘ₗ
        (H.addBasepoint r₀).epsilonProjection (ZMod 2) (ZMod 2)
          (H.addBasepointEpsilonClassEquiv r₀ c) =
      (H.epsilonProjection (ZMod 2) (ZMod 2) c).rTensor (ZMod 2 × ZMod 2) ∘ₗ
        (H.addBasepointProdEquiv r₀).toLinearMap := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, addBasepointProdEquiv_apply,
    map_add, LinearMap.rTensor_tmul]
  congr 2 <;> ext x <;>
    simp [addBasepointChainProdEquiv_apply_fst, addBasepointChainProdEquiv_apply_snd,
      Finsupp.filter_apply, epsilonClass_addBasepointGenerator_eq_addBasepointEpsilonClassEquiv_iff]

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (hr₀ : r₀ ∈ Set.range H.basepoint)
  (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)

/-- **Adding a basepoint intertwines the projections onto the summands.** Under the identification
`\widetilde{HF}(H') ≅ \widetilde{HF}(H) ⊗ W` of
`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`, the projection onto the summand of
the class corresponding to `c` is the projection onto the summand of `c` tensored with the identity
of `W`. -/
theorem hatHomologyAddBasepointEquiv_hatHomologyProjection (c : H.EpsilonClass)
    (a : (H.addBasepoint r₀).hatHomology (addBasepointEuler χ r₀)
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)) :
    H.hatHomologyAddBasepointEquiv hr₀ hd
        ((H.addBasepoint r₀).hatHomologyProjection
          (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
          (H.addBasepointEpsilonClassEquiv r₀ c) a) =
      (H.hatHomologyProjection hd c).rTensor (ZMod 2 × ZMod 2)
        (H.hatHomologyAddBasepointEquiv hr₀ hd a) := by
  obtain ⟨b, rfl⟩ := (H.hatHomologyAddBasepointEquiv hr₀ hd).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction b using TensorProduct.inductionOn with
  | add b b' hb hb' => rw [map_add, map_add, map_add, hb, hb', map_add]
  | tmul y w =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.rTensor_tmul, hatHomologyProjection_mk, ← LinearEquiv.eq_symm_apply,
      hatHomologyAddBasepointEquiv_symm_mk_tmul, hatHomologyAddBasepointEquiv_symm_mk_tmul,
      hatHomologyProjection_mk]
    refine congrArg _ (Subtype.ext ?_)
    rw [LinearEquiv.eq_symm_apply]
    exact congr($(addBasepointProdEquiv_comp_epsilonProjection r₀ c)
      ((H.addBasepointProdEquiv r₀).symm ((z : H.Generator →₀ ZMod 2) ⊗ₜ w))).trans
        (by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul])

/-- The identification `\widetilde{HF}(H') ≅ \widetilde{HF}(H) ⊗ W` carries the summand of the
class corresponding to `c` onto the image of `\widetilde{HF}(H, c) ⊗ W`. -/
theorem map_hatHomologyAddBasepointEquiv_hatHomologySummand (c : H.EpsilonClass) :
    ((H.addBasepoint r₀).hatHomologySummand
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
        (H.addBasepointEpsilonClassEquiv r₀ c)).map
        (H.hatHomologyAddBasepointEquiv hr₀ hd).toLinearMap =
      LinearMap.range ((H.hatHomologySummand hd c).subtype.rTensor (ZMod 2 × ZMod 2)) := by
  have h : (H.hatHomologyAddBasepointEquiv hr₀ hd).toLinearMap ∘ₗ
      (H.addBasepoint r₀).hatHomologyProjection
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
        (H.addBasepointEpsilonClassEquiv r₀ c) =
      (H.hatHomologyProjection hd c).rTensor (ZMod 2 × ZMod 2) ∘ₗ
        (H.hatHomologyAddBasepointEquiv hr₀ hd).toLinearMap :=
    LinearMap.ext (H.hatHomologyAddBasepointEquiv_hatHomologyProjection hr₀ hd c)
  rw [hatHomologySummand, ← LinearMap.range_comp, h,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.rTensor_range]
  rfl

/-- **Adding a basepoint tensors each summand of the hat homology with `W`.** For a basepoint added
in a region containing a basepoint, the summand of the class corresponding to `c` in the hat
homology of the new diagram is `\widetilde{HF}(H, c) ⊗ W`, with `W = 𝔽₂ × 𝔽₂`. It is the
restriction of `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`
(`TauCeti.HeegaardRegionSystem.rTensor_subtype_hatHomologySummandAddBasepointEquiv`). -/
noncomputable def hatHomologySummandAddBasepointEquiv (c : H.EpsilonClass) :
    (H.addBasepoint r₀).hatHomologySummand
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
        (H.addBasepointEpsilonClassEquiv r₀ c) ≃ₗ[ZMod 2]
      H.hatHomologySummand hd c ⊗[ZMod 2] (ZMod 2 × ZMod 2) :=
  ((H.hatHomologyAddBasepointEquiv hr₀ hd).ofSubmodules _ _
      (H.map_hatHomologyAddBasepointEquiv_hatHomologySummand hr₀ hd c)).trans
    (LinearEquiv.ofInjective _ (Module.Flat.rTensor_preserves_injective_linearMap _
      (H.hatHomologySummand hd c).injective_subtype)).symm

/-- The identification of summands after adding a basepoint, followed by the inclusion of
`\widetilde{HF}(H, c) ⊗ W` into `\widetilde{HF}(H) ⊗ W`, is the restriction of
`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`. -/
@[simp]
theorem rTensor_subtype_hatHomologySummandAddBasepointEquiv (c : H.EpsilonClass)
    (a : (H.addBasepoint r₀).hatHomologySummand
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
      (H.addBasepointEpsilonClassEquiv r₀ c)) :
    (H.hatHomologySummand hd c).subtype.rTensor (ZMod 2 × ZMod 2)
        (H.hatHomologySummandAddBasepointEquiv hr₀ hd c a) =
      H.hatHomologyAddBasepointEquiv hr₀ hd a := by
  rw [hatHomologySummandAddBasepointEquiv, LinearEquiv.trans_apply,
    ← LinearEquiv.ofInjective_apply (h := Module.Flat.rTensor_preserves_injective_linearMap _
      (H.hatHomologySummand hd c).injective_subtype), LinearEquiv.apply_symm_apply]
  rfl

/-- **Adding a basepoint doubles the dimension of each summand** of the hat homology. -/
theorem finrank_hatHomologySummand_addBasepoint (c : H.EpsilonClass) :
    finrank (ZMod 2) ((H.addBasepoint r₀).hatHomologySummand
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
        (H.addBasepointEpsilonClassEquiv r₀ c)) =
      2 * finrank (ZMod 2) (H.hatHomologySummand hd c) := by
  rw [(H.hatHomologySummandAddBasepointEquiv hr₀ hd c).finrank_eq, finrank_tensorProduct,
    finrank_prod, finrank_self, mul_comm]

end AddBasepoint

section StableClass

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  [DecidableEq H.EpsilonClass] (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)

/-- The **stable class of the summand of an `ε`-class**: the stable class
`[\widetilde{HF}(H, c), b(H)]` of the summand of `c` with the number of basepoints
(`TauCeti.stableClass`), recorded as `dim \widetilde{HF}(H, c) / 2 ^ b(H)`. These classes add up
to the stable hat invariant `TauCeti.HeegaardRegionSystem.hatStableClass`
(`TauCeti.HeegaardRegionSystem.sum_hatSummandStableClass`). -/
noncomputable def hatSummandStableClass (c : H.EpsilonClass) : ℚ :=
  stableClass (ZMod 2) (H.hatHomologySummand hd c) (Fintype.card Basepoint)

theorem hatSummandStableClass_def (c : H.EpsilonClass) :
    H.hatSummandStableClass hd c =
      stableClass (ZMod 2) (H.hatHomologySummand hd c) (Fintype.card Basepoint) :=
  (rfl)

/-- The stable classes of the summands add up to the stable hat invariant. -/
theorem sum_hatSummandStableClass [Fintype H.EpsilonClass] :
    ∑ c, H.hatSummandStableClass hd c = H.hatStableClass χ hd := by
  simp_rw [hatSummandStableClass_def, hatStableClass_def, stableClass_def,
    finrank_hatHomology_eq_sum hd, Nat.cast_sum, Finset.sum_div]

/-- **The stable class of each summand is unchanged by a stabilization of type `g`.** -/
@[simp]
theorem hatSummandStableClass_stabilize (r₀ : Region)
    [DecidableEq (H.stabilize r₀).EpsilonClass] (c : H.EpsilonClass) :
    (H.stabilize r₀).hatSummandStableClass (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) =
      H.hatSummandStableClass hd c :=
  ((H.hatHomologySummandStabilizeEquiv r₀ hd c).stableClass_eq _).symm

/-- **The stable class of each summand is unchanged by a stabilization of type `b`**: adding a
basepoint in a region containing a basepoint tensors the summand with `W` and adds one
basepoint. -/
@[simp]
theorem hatSummandStableClass_addBasepoint {r₀ : Region} (hr₀ : r₀ ∈ Set.range H.basepoint)
    [DecidableEq (H.addBasepoint r₀).EpsilonClass] (c : H.EpsilonClass) :
    (H.addBasepoint r₀).hatSummandStableClass
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
        (H.addBasepointEpsilonClassEquiv r₀ c) =
      H.hatSummandStableClass hd c := by
  rw [hatSummandStableClass_def, hatSummandStableClass_def, Fintype.card_sum, Fintype.card_unit,
    (H.hatHomologySummandAddBasepointEquiv hr₀ hd c).stableClass_eq,
    stableClass_tensorProduct_prod]

end StableClass

/-! ### Examples -/

section LensSpace

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p}

/-- Each summand of the hat homology of the genus-one diagram of `L(p, q)` has dimension one: the
hat differential vanishes and each `ε`-class contains exactly one generator. -/
theorem finrank_hatHomologySummand_lensSpace [DecidableEq (lensSpace p q r).EpsilonClass]
    (c : (lensSpace p q r).EpsilonClass) :
    finrank (ZMod 2)
        ((lensSpace p q r).hatHomologySummand (hatDifferential_lensSpace_comp_self_eq_zero p q r)
          c) = 1 := by
  rw [finrank_hatHomologySummand_of_hatDifferential_eq_zero _ hatDifferential_lensSpace]
  obtain ⟨x, rfl⟩ := epsilonClass_surjective _ c
  have : Unique {y // (lensSpace p q r).epsilonClass y = (lensSpace p q r).epsilonClass x} :=
    ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext (epsilonClass_lensSpace_injective y.property)⟩
  exact Nat.card_unique

/-- **The summands of a lens space with an added basepoint.** After adding a basepoint to the
genus-one diagram of `L(p, q)`, each of the `p` summands of the hat homology has dimension
`2 = 1 · dim W`. For `S³ = L(1, 1)` this is the twice-pointed diagram, whose single summand has
dimension two although `HF̂(S³)` has dimension one. -/
theorem finrank_hatHomologySummand_addBasepoint_lensSpace
    [DecidableEq ((lensSpace p q r).addBasepoint r).EpsilonClass]
    (c : ((lensSpace p q r).addBasepoint r).EpsilonClass) :
    finrank (ZMod 2) (((lensSpace p q r).addBasepoint r).hatHomologySummand
      ((lensSpace p q r).hatDifferential_addBasepoint_comp_self_eq_zero
        mem_range_basepoint_lensSpace (hatDifferential_lensSpace_comp_self_eq_zero p q r)) c) =
      2 := by
  classical
  obtain ⟨c, rfl⟩ := ((lensSpace p q r).addBasepointEpsilonClassEquiv r).surjective c
  rw [finrank_hatHomologySummand_addBasepoint mem_range_basepoint_lensSpace
    (hatDifferential_lensSpace_comp_self_eq_zero p q r), finrank_hatHomologySummand_lensSpace]

end LensSpace

end HeegaardRegionSystem

end TauCeti
