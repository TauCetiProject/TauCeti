/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Retraction
public import TauCeti.LowDimTopology.Heegaard.StableInvariant.Equiv
public import TauCeti.LowDimTopology.Heegaard.StableInvariant.Summand
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# The stable objects of the `ε`-class summands of the hat complex

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`,
whose hat differential squares to zero. Its generators fall into `ε`-classes
(`TauCeti.HeegaardRegionSystem.EpsilonClass`), which on an actual diagram are the spin^c structures
represented by generators, and the hat differential preserves the chains supported on each class
(`TauCeti.HeegaardRegionSystem.hatDifferential_mem_epsilonSummand`). Ozsváth, Stipsicz and Szabó
attach to a nice diagram the stable class of its hat complex with its number of basepoints, one
spin^c structure at a time. This file does this at the level of complexes: it attaches to each
`ε`-class `c` a complex with a point count, and shows that the stable equivalences of
`TauCeti.LowDimTopology.Heegaard.StableInvariant.Equiv` respect the splitting into classes.

* **The summand complex.** The hat differential restricts to the chains supported on `c`
  (`TauCeti.HeegaardRegionSystem.hatSummandDifferential`). With the number of basepoints this is
  the complex with a point count `TauCeti.HeegaardRegionSystem.hatSummandStableComplex`, whose class
  is the stable object `TauCeti.HeegaardRegionSystem.hatSummandStableObject` of `c`.
* **Its homology.** The inclusion of the chains supported on `c` identifies the homology of the
  summand complex with the summand `\widetilde{HF}(H, c)` of the hat homology
  (`TauCeti.HeegaardRegionSystem.hatSummandHomologyEquiv`): the projection onto the chains of `c`
  is a chain map retracting the inclusion. So the stable class of the stable object of `c` is the
  stable class `TauCeti.HeegaardRegionSystem.hatSummandStableClass` of its summand
  (`TauCeti.HeegaardRegionSystem.stableClass_hatSummandStableObject`).
* **Type `g`.** Stabilizing in a region identifies the chains supported on `c` with those
  supported on the corresponding class of the stabilized diagram
  (`TauCeti.HeegaardRegionSystem.stabilizeSummandChainEquiv`, the restriction of
  `TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`), compatibly with the differentials. This is a
  stable equivalence of summand complexes with the same point count
  (`TauCeti.HeegaardRegionSystem.hatSummandStableHomotopyEquivStabilize`).
* **Type `b`.** Adding a basepoint in a region containing one identifies the chains supported on
  the class corresponding to `c` with the chains supported on `c` tensored with `W = 𝔽₂ × 𝔽₂`
  (`TauCeti.HeegaardRegionSystem.addBasepointSummandProdEquiv`, the restriction of
  `TauCeti.HeegaardRegionSystem.addBasepointProdEquiv`), carrying the differential to `∂ ⊗ 1`. This
  is a stable equivalence from the summand complex of the new diagram with one more point to that
  of the old one (`TauCeti.HeegaardRegionSystem.hatSummandStableHomotopyEquivAddBasepoint`).

Hence the stable object of each `ε`-class is unchanged by both stabilizations
(`TauCeti.HeegaardRegionSystem.hatSummandStableObject_stabilize` and
`TauCeti.HeegaardRegionSystem.hatSummandStableObject_addBasepoint`), which refines the invariance
of the stable classes of the summands of the hat homology
(`TauCeti.HeegaardRegionSystem.hatSummandStableClass_stabilize` and
`TauCeti.HeegaardRegionSystem.hatSummandStableClass_addBasepoint`) to the level of complexes.

As in `TauCeti.LowDimTopology.Heegaard.StableInvariant`, the complexes count domains, no niceness
is assumed, and `∂ ∘ ∂ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hatSummandDifferential`: the hat differential on the chains
  supported on an `ε`-class.
* `TauCeti.HeegaardRegionSystem.hatSummandStableComplex`,
  `TauCeti.HeegaardRegionSystem.hatSummandStableObject`: the summand complex of an `ε`-class with
  the number of basepoints, and its stable object.
* `TauCeti.HeegaardRegionSystem.hatSummandHomologyEquiv`: the homology of the summand complex of
  `c` is the summand `\widetilde{HF}(H, c)` of the hat homology.
* `TauCeti.HeegaardRegionSystem.stabilizeSummandChainEquiv` and
  `TauCeti.HeegaardRegionSystem.addBasepointSummandProdEquiv`: the identifications of the summand
  chain groups under the two stabilizations.
* `TauCeti.HeegaardRegionSystem.hatSummandStableHomotopyEquivStabilize` and
  `TauCeti.HeegaardRegionSystem.hatSummandStableHomotopyEquivAddBasepoint`: the stable
  equivalences of summand complexes under the two stabilizations.

## Main results

* `TauCeti.HeegaardRegionSystem.stableClass_hatSummandStableObject`: the stable class of the stable
  object of `c` is the stable class of the summand `\widetilde{HF}(H, c)`.
* `TauCeti.HeegaardRegionSystem.hatSummandStableObject_stabilize` and
  `TauCeti.HeegaardRegionSystem.hatSummandStableObject_addBasepoint`: the stable object of each
  `ε`-class is unchanged by the stabilizations of types `g` and `b`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the splitting of the chain
  complexes along spin^c structures).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definitions 1.1 and 6.13 (the stable invariant as a pair up to tensoring with `W`) and §7 (the
  stabilizations of types `g` and `b`).
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {χ : Region → ℤ}

/-! ### The summand complex of an `ε`-class -/

section Complex

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable (H χ) in
/-- The **hat differential of the summand of the `ε`-class `c`**: the restriction of the hat
differential to the chains supported on `c`, which it preserves. -/
noncomputable def hatSummandDifferential (c : H.EpsilonClass) :
    Module.End (ZMod 2) (H.epsilonSummand (ZMod 2) c) :=
  (H.hatDifferential χ).restrict fun _ hv => hatDifferential_mem_epsilonSummand hv

/-- The hat differential of the summand of `c` is the hat differential of the chains supported on
`c`. -/
@[simp]
theorem coe_hatSummandDifferential_apply (c : H.EpsilonClass)
    (v : H.epsilonSummand (ZMod 2) c) :
    (H.hatSummandDifferential χ c v : H.Generator →₀ ZMod 2) = H.hatDifferential χ v :=
  (rfl)

/-- The inclusion of the chains supported on `c` is a chain map. -/
theorem subtype_comp_hatSummandDifferential (c : H.EpsilonClass) :
    (H.epsilonSummand (ZMod 2) c).subtype ∘ₗ H.hatSummandDifferential χ c =
      H.hatDifferential χ ∘ₗ (H.epsilonSummand (ZMod 2) c).subtype :=
  LinearMap.ext fun _ => (rfl)

/-- The hat differential of a summand squares to zero when the hat differential does. -/
theorem hatSummandDifferential_comp_self_eq_zero
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    H.hatSummandDifferential χ c ∘ₗ H.hatSummandDifferential χ c = 0 :=
  LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hd v)

variable (H) in
/-- The **homology of the summand complex of the `ε`-class `c`**, for a diagram whose hat
differential squares to zero. It is the summand `\widetilde{HF}(H, c)` of the hat homology
(`TauCeti.HeegaardRegionSystem.hatSummandHomologyEquiv`). -/
abbrev hatSummandHomology (χ : Region → ℤ) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (c : H.EpsilonClass) : Type _ :=
  LinearMap.homology (M := H.epsilonSummand (ZMod 2) c) (H.hatSummandDifferential χ c)
    (H.hatSummandDifferential_comp_self_eq_zero hd c)

variable [Fintype Basepoint]

variable (H) in
/-- The **summand complex of the `ε`-class `c` with the number of basepoints**: the chains supported
on `c` with the hat differential, and the number `b(H)` of basepoints, for a diagram whose hat
differential squares to zero. -/
@[expose] noncomputable def hatSummandStableComplex (χ : Region → ℤ)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    StableComplex.{0, u} (ZMod 2) where
  carrier := H.epsilonSummand (ZMod 2) c
  differential := H.hatSummandDifferential χ c
  differential_comp_self := H.hatSummandDifferential_comp_self_eq_zero hd c
  pointCount := Fintype.card Basepoint

@[simp]
theorem hatSummandStableComplex_differential
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    (H.hatSummandStableComplex χ hd c).differential = H.hatSummandDifferential χ c :=
  (rfl)

@[simp]
theorem hatSummandStableComplex_pointCount
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    (H.hatSummandStableComplex χ hd c).pointCount = Fintype.card Basepoint :=
  (rfl)

variable (H) in
/-- The **stable object of the `ε`-class `c`**: the class of its summand complex with the number of
basepoints. Its stable class is the stable class of the summand `\widetilde{HF}(H, c)` of the hat
homology (`TauCeti.HeegaardRegionSystem.stableClass_hatSummandStableObject`). -/
noncomputable def hatSummandStableObject (χ : Region → ℤ)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    StableObject.{0, u} (ZMod 2) :=
  ⟦H.hatSummandStableComplex χ hd c⟧

theorem hatSummandStableObject_def (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (c : H.EpsilonClass) :
    H.hatSummandStableObject χ hd c = ⟦H.hatSummandStableComplex χ hd c⟧ :=
  (rfl)

end Complex

/-! ### The homology of the summand complex -/

section Homology

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [DecidableEq H.EpsilonClass]
  (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)

variable (H) in
/-- The projection onto the chains supported on `c`, as a map to them: the projection
`TauCeti.HeegaardRegionSystem.epsilonProjection` with its codomain restricted. -/
private noncomputable def summandRetraction (c : H.EpsilonClass) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.epsilonSummand (ZMod 2) c :=
  (H.epsilonProjection (ZMod 2) (ZMod 2) c).codRestrict _
    (H.epsilonProjection_mem_epsilonSummand (ZMod 2) c)

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The projection onto the chains supported on `c` retracts their inclusion. -/
private theorem summandRetraction_comp_subtype (c : H.EpsilonClass) :
    H.summandRetraction c ∘ₗ (H.epsilonSummand (ZMod 2) c).subtype = LinearMap.id :=
  LinearMap.ext fun v => Subtype.ext (epsilonProjection_eq_self_iff_mem.mpr v.property)

/-- The projection onto the chains supported on `c` is a chain map. -/
private theorem summandRetraction_comp_hatDifferential (c : H.EpsilonClass) :
    H.summandRetraction c ∘ₗ H.hatDifferential χ =
      H.hatSummandDifferential χ c ∘ₗ H.summandRetraction c :=
  LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (epsilonProjection_comp_hatDifferential (χ := χ) c) v)

omit [DecidableEq H.EpsilonClass] in
variable (H χ) in
/-- The map from the homology of the summand complex of `c` to the hat homology induced by the
inclusion of the chains supported on `c`. It is injective
(`TauCeti.HeegaardRegionSystem.hatSummandHomologyMap_injective`), with image the summand
`\widetilde{HF}(H, c)` (`TauCeti.HeegaardRegionSystem.range_hatSummandHomologyMap`). -/
noncomputable def hatSummandHomologyMap (c : H.EpsilonClass) :
    H.hatSummandHomology χ hd c →ₗ[ZMod 2] H.hatHomology χ hd :=
  LinearMap.homologyMap (H.epsilonSummand (ZMod 2) c).subtype _ hd
    (subtype_comp_hatSummandDifferential c)

omit [DecidableEq H.EpsilonClass] in
/-- The map from the homology of the summand complex of `c` to the hat homology is the map
induced by the inclusion of the chains supported on `c`. As a simp lemma it lets `simp` evaluate
the map on the class of a cycle through `LinearMap.homologyMap_mk`: a lemma stated directly on
`Submodule.Quotient.mk` cannot be written, since `AddCommGroup` on the cycles of the summand complex
is not found by instance search. -/
@[simp]
theorem hatSummandHomologyMap_eq_homologyMap (c : H.EpsilonClass) :
    H.hatSummandHomologyMap χ hd c =
      LinearMap.homologyMap (H.epsilonSummand (ZMod 2) c).subtype _ hd
        (subtype_comp_hatSummandDifferential c) :=
  (rfl)

omit [DecidableEq H.EpsilonClass] in
/-- The map induced by the inclusion sends the class of a cycle supported on `c` to its class in
the hat homology. -/
theorem hatSummandHomologyMap_homologyπ (c : H.EpsilonClass)
    (z : LinearMap.ker (M := H.epsilonSummand (ZMod 2) c) (H.hatSummandDifferential χ c)) :
    H.hatSummandHomologyMap χ hd c
        (LinearMap.homologyπ (M := H.epsilonSummand (ZMod 2) c) _
          (H.hatSummandDifferential_comp_self_eq_zero hd c) z) =
      (H.hatDifferential χ).homologyπ hd ⟨(z : H.epsilonSummand (ZMod 2) c),
        LinearMap.map_mem_ker_of_comp_eq _ (subtype_comp_hatSummandDifferential c) z.property⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ z.property

omit [DecidableEq H.EpsilonClass] in
/-- **The map induced by the inclusion of the chains supported on `c` is injective** on
homology. -/
theorem hatSummandHomologyMap_injective (c : H.EpsilonClass) :
    Function.Injective (H.hatSummandHomologyMap χ hd c) := by
  classical
  exact LinearMap.homologyMap_injective_of_comp_eq_id _ hd (subtype_comp_hatSummandDifferential c)
    (summandRetraction_comp_hatDifferential (χ := χ) c) (summandRetraction_comp_subtype c)

/-- **The image of the map induced by the inclusion of the chains supported on `c` is the summand
`\widetilde{HF}(H, c)`** of the hat homology. -/
theorem range_hatSummandHomologyMap (c : H.EpsilonClass) :
    LinearMap.range (H.hatSummandHomologyMap χ hd c) = H.hatHomologySummand hd c := by
  rw [hatSummandHomologyMap, LinearMap.range_homologyMap_eq_range_homologyMap_comp _ hd
    (subtype_comp_hatSummandDifferential c) (summandRetraction_comp_hatDifferential (χ := χ) c)
    (summandRetraction_comp_subtype c), hatHomologySummand_def]
  -- The inclusion after the retraction is the projection onto the chains supported on `c`.
  congr 1
  refine LinearMap.ext fun a => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [hatHomologyProjection_mk, LinearMap.homologyMap_mk]
  rfl

/-- **The homology of the summand complex of `c` is the summand `\widetilde{HF}(H, c)`** of the
hat homology, by the map induced by the inclusion of the chains supported on `c`
(`TauCeti.HeegaardRegionSystem.coe_hatSummandHomologyEquiv_apply`), which is injective with that
image. -/
noncomputable def hatSummandHomologyEquiv (c : H.EpsilonClass) :
    H.hatSummandHomology χ hd c ≃ₗ[ZMod 2] H.hatHomologySummand hd c :=
  (LinearEquiv.ofInjective _ (H.hatSummandHomologyMap_injective hd c)).trans
    (LinearEquiv.ofEq _ _ (H.range_hatSummandHomologyMap hd c))

/-- The identification of the homology of the summand complex of `c` with `\widetilde{HF}(H, c)`
is the map induced by the inclusion of the chains supported on `c`. -/
@[simp]
theorem coe_hatSummandHomologyEquiv_apply (c : H.EpsilonClass) (a : H.hatSummandHomology χ hd c) :
    (H.hatSummandHomologyEquiv hd c a : H.hatHomology χ hd) = H.hatSummandHomologyMap χ hd c a :=
  (rfl)

/-- **The stable class of the stable object of an `ε`-class** is the stable class of the summand
`\widetilde{HF}(H, c)` of the hat homology with the number of basepoints. -/
@[simp]
theorem stableClass_hatSummandStableObject [Fintype Basepoint] (c : H.EpsilonClass) :
    (H.hatSummandStableObject χ hd c).stableClass = H.hatSummandStableClass hd c := by
  rw [hatSummandStableObject_def, StableObject.stableClass_mk, hatSummandStableComplex_pointCount,
    hatSummandStableClass_def]
  -- The carrier and differential of `hatSummandStableComplex` are the chains supported on `c` and
  -- the hat differential of the summand by definition; they occur in the type of the homology, so
  -- they cannot be rewritten.
  exact (H.hatSummandHomologyEquiv hd c).stableClass_eq _

end Homology

/-! ### Stabilization of type `g` -/

section Stabilize

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region)

/-- **Stabilization identifies the summand chain groups**: the identification
`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` of hat chain groups restricts to an
identification of the chains supported on `c` with the chains supported on the corresponding class
of the stabilized diagram. -/
noncomputable def stabilizeSummandChainEquiv (c : H.EpsilonClass) :
    H.epsilonSummand (ZMod 2) c ≃ₗ[ZMod 2]
      (H.stabilize r₀).epsilonSummand (ZMod 2) (H.stabilizeEpsilonClassEquiv r₀ c) :=
  (H.stabilizeChainEquiv (ZMod 2) r₀).ofSubmodules _ _
    (H.map_stabilizeChainEquiv_epsilonSummand r₀ c)

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The identification of summand chain groups under stabilization is the restriction of
`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`. -/
@[simp]
theorem coe_stabilizeSummandChainEquiv_apply (c : H.EpsilonClass)
    (v : H.epsilonSummand (ZMod 2) c) :
    (H.stabilizeSummandChainEquiv r₀ c v : (H.stabilize r₀).Generator →₀ ZMod 2) =
      H.stabilizeChainEquiv (ZMod 2) r₀ v :=
  (rfl)

/-- The identification of summand chain groups under stabilization intertwines the hat
differentials of the summands. -/
theorem hatSummandDifferential_comp_stabilizeSummandChainEquiv (c : H.EpsilonClass) :
    (H.stabilize r₀).hatSummandDifferential (stabilizeEuler χ r₀)
          (H.stabilizeEpsilonClassEquiv r₀ c) ∘ₗ
        (H.stabilizeSummandChainEquiv r₀ c).toLinearMap =
      (H.stabilizeSummandChainEquiv r₀ c).toLinearMap ∘ₗ H.hatSummandDifferential χ c :=
  LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (H.hatDifferential_comp_stabilizeChainEquiv r₀ (χ := χ)) v)

/-- **Stabilization of type `g` is a stable equivalence of summand complexes** with the same number
of basepoints: the summand complex of the class corresponding to `c` in the stabilized diagram is
isomorphic to that of `c`, by `TauCeti.HeegaardRegionSystem.stabilizeSummandChainEquiv`. This is
the restriction of `TauCeti.HeegaardRegionSystem.hatStableHomotopyEquivStabilize` to the `ε`-class
`c`. -/
noncomputable def hatSummandStableHomotopyEquivStabilize (c : H.EpsilonClass) (b : ℕ) :
    StableHomotopyEquiv (ZMod 2)
      (M := (H.stabilize r₀).epsilonSummand (ZMod 2) (H.stabilizeEpsilonClassEquiv r₀ c))
      (N := H.epsilonSummand (ZMod 2) c)
      ((H.stabilize r₀).hatSummandDifferential (stabilizeEuler χ r₀)
        (H.stabilizeEpsilonClassEquiv r₀ c)) b
      (H.hatSummandDifferential χ c) b :=
  .ofLinearHomotopyEquiv (.ofLinearEquiv (H.stabilizeSummandChainEquiv r₀ c).symm
    (by
      rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc,
        LinearEquiv.eq_comp_toLinearMap_symm]
      exact H.hatSummandDifferential_comp_stabilizeSummandChainEquiv r₀ c)) b

@[simp]
theorem hatSummandStableHomotopyEquivStabilize_sourceFactors (c : H.EpsilonClass) (b : ℕ) :
    (H.hatSummandStableHomotopyEquivStabilize r₀ (χ := χ) c b).sourceFactors = 0 :=
  (rfl)

@[simp]
theorem hatSummandStableHomotopyEquivStabilize_targetFactors (c : H.EpsilonClass) (b : ℕ) :
    (H.hatSummandStableHomotopyEquivStabilize r₀ (χ := χ) c b).targetFactors = 0 :=
  (rfl)

/-- **The stable object of each `ε`-class is unchanged by a stabilization of type `g`.** -/
@[simp]
theorem hatSummandStableObject_stabilize [Fintype Basepoint]
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    (H.stabilize r₀).hatSummandStableObject (stabilizeEuler χ r₀)
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) =
      H.hatSummandStableObject χ hd c :=
  StableObject.mk_eq_mk (H.hatSummandStableHomotopyEquivStabilize r₀ c _)

end Stabilize

/-! ### Stabilization of type `b` -/

section AddBasepoint

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r₀ : Region}

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
variable (r₀) in
/-- The identification `CF̂(H') ≅ CF̂(H) ⊗ W` of
`TauCeti.HeegaardRegionSystem.addBasepointProdEquiv` carries the chains supported on the class
corresponding to `c` onto the image of the chains supported on `c` tensored with `W`. -/
theorem map_addBasepointProdEquiv_epsilonSummand (c : H.EpsilonClass) :
    ((H.addBasepoint r₀).epsilonSummand (ZMod 2) (H.addBasepointEpsilonClassEquiv r₀ c)).map
        (H.addBasepointProdEquiv r₀).toLinearMap =
      LinearMap.range ((H.epsilonSummand (ZMod 2) c).subtype.rTensor (ZMod 2 × ZMod 2)) := by
  classical
  rw [← range_epsilonProjection (H := H.addBasepoint r₀) (ZMod 2),
    LinearMap.map_range_eq_range_of_comp_eq _ (LinearEquiv.surjective _)
      (H.addBasepointProdEquiv_comp_epsilonProjection r₀ c).symm,
    LinearMap.rTensor_range, range_epsilonProjection]

variable (r₀) in
/-- **Adding a basepoint tensors each summand chain group with `W`.** For the class corresponding
to `c`, the chains of the new diagram supported on it are the chains of the old diagram supported
on `c`, tensored with `W = 𝔽₂ × 𝔽₂`. It is the restriction of
`TauCeti.HeegaardRegionSystem.addBasepointProdEquiv`
(`TauCeti.HeegaardRegionSystem.rTensor_subtype_addBasepointSummandProdEquiv`). -/
noncomputable def addBasepointSummandProdEquiv (c : H.EpsilonClass) :
    (H.addBasepoint r₀).epsilonSummand (ZMod 2) (H.addBasepointEpsilonClassEquiv r₀ c) ≃ₗ[ZMod 2]
      H.epsilonSummand (ZMod 2) c ⊗[ZMod 2] (ZMod 2 × ZMod 2) :=
  (H.addBasepointProdEquiv r₀).ofSubmodulesRTensor _ _
    (H.map_addBasepointProdEquiv_epsilonSummand r₀ c)

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The identification of summand chain groups after adding a basepoint, followed by the inclusion
of the chains supported on `c` tensored with `W`, is the restriction of
`TauCeti.HeegaardRegionSystem.addBasepointProdEquiv`. -/
@[simp]
theorem rTensor_subtype_addBasepointSummandProdEquiv (c : H.EpsilonClass)
    (v : (H.addBasepoint r₀).epsilonSummand (ZMod 2) (H.addBasepointEpsilonClassEquiv r₀ c)) :
    (H.epsilonSummand (ZMod 2) c).subtype.rTensor (ZMod 2 × ZMod 2)
        (H.addBasepointSummandProdEquiv r₀ c v) =
      H.addBasepointProdEquiv r₀ v :=
  LinearEquiv.rTensor_subtype_ofSubmodulesRTensor _ _ _ _ v

/-- After adding a basepoint in a region containing one, the identification of summand chain groups
carries the hat differential of the summand of the class corresponding to `c` to the hat
differential of the summand of `c` tensored with the identity of `W`. -/
theorem addBasepointSummandProdEquiv_comp_hatSummandDifferential
    (hr₀ : r₀ ∈ Set.range H.basepoint) (c : H.EpsilonClass) :
    (H.addBasepointSummandProdEquiv r₀ c).toLinearMap ∘ₗ
        (H.addBasepoint r₀).hatSummandDifferential (addBasepointEuler χ r₀)
          (H.addBasepointEpsilonClassEquiv r₀ c) =
      (H.hatSummandDifferential χ c).rTensor (ZMod 2 × ZMod 2) ∘ₗ
        (H.addBasepointSummandProdEquiv r₀ c).toLinearMap := by
  refine LinearMap.ext fun v => Module.Flat.rTensor_preserves_injective_linearMap _
    (H.epsilonSummand (ZMod 2) c).injective_subtype ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    rTensor_subtype_addBasepointSummandProdEquiv, ← LinearMap.comp_apply (LinearMap.rTensor _ _),
    ← LinearMap.rTensor_comp, subtype_comp_hatSummandDifferential, LinearMap.rTensor_comp,
    LinearMap.comp_apply, rTensor_subtype_addBasepointSummandProdEquiv,
    coe_hatSummandDifferential_apply]
  exact LinearMap.congr_fun (H.addBasepointProdEquiv_comp_hatDifferential hr₀) _

/-- **Adding a basepoint is a stable equivalence of summand complexes**: for a basepoint added in a
region containing a basepoint, the summand complex of the class corresponding to `c` in the new
diagram, with `b + 1` points, is stably equivalent to the summand complex of `c` with `b` points, by
the identification of `TauCeti.HeegaardRegionSystem.addBasepointSummandProdEquiv`. This is the
restriction of `TauCeti.HeegaardRegionSystem.hatStableHomotopyEquivAddBasepoint` to the `ε`-class
`c`. -/
noncomputable def hatSummandStableHomotopyEquivAddBasepoint (hr₀ : r₀ ∈ Set.range H.basepoint)
    (c : H.EpsilonClass) (b : ℕ) :
    StableHomotopyEquiv (ZMod 2)
      (M := (H.addBasepoint r₀).epsilonSummand (ZMod 2) (H.addBasepointEpsilonClassEquiv r₀ c))
      (N := H.epsilonSummand (ZMod 2) c)
      ((H.addBasepoint r₀).hatSummandDifferential (addBasepointEuler χ r₀)
        (H.addBasepointEpsilonClassEquiv r₀ c)) (b + 1)
      (H.hatSummandDifferential χ c) b :=
  .ofLinearEquivProd (H.addBasepointSummandProdEquiv r₀ c)
    (H.addBasepointSummandProdEquiv_comp_hatSummandDifferential hr₀ c)

@[simp]
theorem hatSummandStableHomotopyEquivAddBasepoint_sourceFactors
    (hr₀ : r₀ ∈ Set.range H.basepoint) (c : H.EpsilonClass) (b : ℕ) :
    (H.hatSummandStableHomotopyEquivAddBasepoint (χ := χ) hr₀ c b).sourceFactors = 0 :=
  StableHomotopyEquiv.ofLinearEquivProd_sourceFactors _ _

@[simp]
theorem hatSummandStableHomotopyEquivAddBasepoint_targetFactors
    (hr₀ : r₀ ∈ Set.range H.basepoint) (c : H.EpsilonClass) (b : ℕ) :
    (H.hatSummandStableHomotopyEquivAddBasepoint (χ := χ) hr₀ c b).targetFactors = 1 :=
  StableHomotopyEquiv.ofLinearEquivProd_targetFactors _ _

variable [Fintype Basepoint]

/-- **The stable object of each `ε`-class is unchanged by a stabilization of type `b`**: adding a
basepoint in a region containing a basepoint. -/
@[simp]
theorem hatSummandStableObject_addBasepoint (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (c : H.EpsilonClass) :
    (H.addBasepoint r₀).hatSummandStableObject (addBasepointEuler χ r₀)
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
        (H.addBasepointEpsilonClassEquiv r₀ c) =
      H.hatSummandStableObject χ hd c := by
  refine StableObject.mk_eq_mk ?_
  rw [hatSummandStableComplex_pointCount, Fintype.card_sum, Fintype.card_unit]
  exact H.hatSummandStableHomotopyEquivAddBasepoint hr₀ c _

end AddBasepoint

end HeegaardRegionSystem

end TauCeti
