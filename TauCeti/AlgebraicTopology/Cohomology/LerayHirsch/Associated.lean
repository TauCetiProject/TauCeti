/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.SerreFibration
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion

/-!
# The Leray–Hirsch theorem for associated bundles

Let `P` be a principal `G`-bundle over a space `B`, let `F` be a space with a continuous
action of `G`, and let `π : P ×_G F → B` be the associated bundle, with fibre `F`. Every frame `p`,
a point of the total space of `P`, includes `F` as the fibre over `p.proj` by `v ↦ [p, v]`
(`TauCeti.AssociatedBundle.fiberInclusion`). Let `k` be a commutative ring and let
`e d : ι d → Hᵈ(P ×_G F; k)` be families of global classes, finite for `d ≤ n`. This file proves the
**Leray–Hirsch theorem** for `π`: if the classes `e d`, for `d ≤ n`, restrict along every fibre
inclusion to a basis of `Hᵈ(F; k)`, then the Leray–Hirsch map

`⨁_{d + q = n} ⨁_{i : ι d} H^q(B; k) ⟶ Hⁿ(P ×_G F; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`,

is bijective (`TauCeti.AssociatedBundle.lerayHirsch_bijective_of_forall_fiberInclusion`). The fibre
inclusions of frames are the fibre inclusions of the preferred charts of `P ×_G F`, so this is the
Leray–Hirsch theorem for fibre bundles, `TopCat.lerayHirsch_bijective_of_exists_fiberInclusion`.

Frames joined by a path give homotopic fibre inclusions, hence the same restriction maps on
cohomology (`TauCeti.AssociatedBundle.singularCohomologyMap_fiberInclusion_eq_of_joined`). So
when the total space of `P` is path connected, the hypothesis on the classes needs to be checked
along a single fibre inclusion only
(`TauCeti.AssociatedBundle.lerayHirsch_bijective_of_fiberInclusion`). This is the form in which
the theorem applies to Borel constructions `EG ×_G F`, whose principal total spaces are highly
connected.

## Main results

* `TauCeti.AssociatedBundle.singularCohomologyMap_fiberInclusion_eq_of_joined`: the fibre
  inclusions of two frames joined by a path induce the same map on cohomology.
* `TauCeti.AssociatedBundle.lerayHirsch_bijective_of_forall_fiberInclusion`: the Leray–Hirsch
  theorem for an associated bundle.
* `TauCeti.AssociatedBundle.lerayHirsch_bijective_of_fiberInclusion`: the same, with the basis
  hypothesis along one fibre inclusion, when the total space of the principal bundle is path
  connected.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch).
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (associated bundles).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Topology

universe w u

namespace TauCeti.AssociatedBundle

variable {G : Type*} {B : Type w} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type w} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- **Joined frames restrict classes in the same way.** If two frames `p` and `q` are joined by a
path in the total space of `P`, their fibre inclusions `F → P ×_G F` induce the same map on
singular cohomology. -/
theorem singularCohomologyMap_fiberInclusion_eq_of_joined {p q : TotalSpace G P} (h : Joined p q)
    {C : Type u} [Category C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k]
    [Linear k C] {M : C} (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (fiberInclusion G F p)) n =
      TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F q)) n :=
  TopCat.Homotopy.congr_singularCohomologyMap (homotopic_fiberInclusion_of_joined h).some R k M n

variable {k : Type w} [CommRing k] {ι : ℕ → Type u} [∀ d, DecidableEq (ι d)]

/-- **The Leray–Hirsch theorem for an associated bundle.** Let `P` be a principal `G`-bundle over
`B` and `F` a space with a continuous action of `G`. Let `e d i ∈ Hᵈ(P ×_G F; k)` be classes,
finitely many in each degree `d ≤ n`, which, for every frame `p` and every `d ≤ n`, restrict along
the fibre inclusion `v ↦ [p, v]` to a basis of `Hᵈ(F; k)`. Then the Leray–Hirsch map
`⨁_{d + q = n} ⨁_{i : ι d} H^q(B; k) ⟶ Hⁿ(P ×_G F; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`,
is bijective. -/
theorem lerayHirsch_bijective_of_forall_fiberInclusion (n : ℕ) (hfin : ∀ d ≤ n, Finite (ι d))
    (e : ∀ d, ι d → (TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (he : ∀ (p : TotalSpace G P), ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (fiberInclusion G F p)) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F p)) d (e d i))) :
    Function.Bijective (TopCat.lerayHirsch (projHom G P F) n e) :=
  TopCat.lerayHirsch_bijective_of_exists_fiberInclusion (p := projHom G P F) (F := TopCat.of F) n
    hfin fun b ↦ ⟨trivializationAt F (AssociatedBundle G P F) b,
      FiberBundle.mem_baseSet_trivializationAt' b, fun d hd ↦ by
        rw [trivialization_fiberInclusion_trivializationAt
          (FiberBundle.mem_baseSet_trivializationAt' b)]
        exact he _ d hd⟩

/-- **The Leray–Hirsch theorem for an associated bundle with a path-connected principal total
space.** Let `P` be a principal `G`-bundle whose total space is path connected, and `F` a space with
a continuous action of `G`. If the classes `e d i ∈ Hᵈ(P ×_G F; k)`, finitely many in each degree
`d ≤ n`, restrict, along the fibre inclusion `v ↦ [p₀, v]` of one frame `p₀` and for every `d ≤ n`,
to a basis of `Hᵈ(F; k)`, then the Leray–Hirsch map `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}` is
bijective in degree `n`. -/
theorem lerayHirsch_bijective_of_fiberInclusion [PathConnectedSpace (TotalSpace G P)] (n : ℕ)
    (hfin : ∀ d ≤ n, Finite (ι d))
    (e : ∀ d, ι d → (TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (p₀ : TotalSpace G P)
    (he : ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (fiberInclusion G F p₀)) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F p₀)) d (e d i))) :
    Function.Bijective (TopCat.lerayHirsch (projHom G P F) n e) :=
  lerayHirsch_bijective_of_forall_fiberInclusion n hfin e fun p d hd ↦ by
    rw [singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined p p₀)]
    exact he d hd

end TauCeti.AssociatedBundle
