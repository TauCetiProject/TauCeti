/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion

/-!
# The Leray–Hirsch theorem for associated bundles

Let `P` be a principal `G`-bundle over a compact base `B`, let `F` be a space with a continuous
action of `G`, and let `π : P ×_G F → B` be the associated bundle, with fibre `F`. Every frame `p`,
a point of the total space of `P`, includes `F` as the fibre over `p.proj` by `v ↦ [p, v]`
(`TauCeti.AssociatedBundle.fiberInclusion`). Let `k` be a commutative ring and let
`e d : ι d → Hᵈ(P ×_G F; k)` be families of global classes. This file proves the **Leray–Hirsch
theorem** for `π`: if the homology `H_d(F; k)` is projective, and finitely generated for `d ≤ n`,
and the classes `e d` restrict along every fibre inclusion to a basis of `Hᵈ(F; k)`, then the
Leray–Hirsch map

`⨁_{d + q = m} ⨁_{i : ι d} H^q(B; k) ⟶ Hᵐ(P ×_G F; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`,

is bijective in every degree `m ≤ n`
(`TauCeti.AssociatedBundle.lerayHirsch_bijective_of_forall_fiberInclusion`). The fibre inclusions
of frames are the fibre inclusions of the preferred charts of `P ×_G F`, and finitely many charts
cover the compact base, so this is the Leray–Hirsch theorem for a finite trivializing cover,
`TopCat.lerayHirsch_bijective_of_trivializations`.

Frames joined by a path give homotopic fibre inclusions, hence the same restriction maps on
cohomology (`TauCeti.AssociatedBundle.singularCohomologyMap_fiberInclusion_eq_of_joined`). So
when the total space of `P` is path connected, the hypothesis on the classes needs to be checked
along a single fibre inclusion only
(`TauCeti.AssociatedBundle.lerayHirsch_bijective_of_fiberInclusion`). This is the form in which
the theorem applies to Borel constructions `EG ×_G F`, whose principal total spaces are highly
connected. If moreover restriction along that fibre inclusion is surjective on cohomology, every
basis of `H^*(F; k)` lifts to such classes
(`TauCeti.AssociatedBundle.exists_lerayHirsch_bijective_of_surjective`).

## Main results

* `TauCeti.AssociatedBundle.singularCohomologyMap_fiberInclusion_eq_of_joined`: the fibre
  inclusions of two frames joined by a path induce the same map on cohomology.
* `TauCeti.AssociatedBundle.lerayHirsch_bijective_of_forall_fiberInclusion`: the Leray–Hirsch
  theorem for an associated bundle over a compact base.
* `TauCeti.AssociatedBundle.lerayHirsch_bijective_of_fiberInclusion`: the same, with the basis
  hypothesis along one fibre inclusion, when the total space of the principal bundle is path
  connected.
* `TauCeti.AssociatedBundle.exists_lerayHirsch_bijective_of_surjective`: if every class of the
  fibre extends, every basis of the cohomology of `F` has lifts for which the Leray–Hirsch map is
  bijective.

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

/-- **Extension of fibre classes is checked in one chart.** Let the total space of `P` be path
connected. If restriction along the fibre inclusion of the preferred chart of `P ×_G F` at `b`, over
one point `x` of its base set, is an epimorphism on `Hⁿ`, then so is restriction along the fibre
inclusion `v ↦ [p, v]` of every frame `p`. -/
theorem epi_singularCohomologyMap_fiberInclusion_of_trivializationAt
    [PathConnectedSpace (TotalSpace G P)] {C : Type u} [Category C] [HasCoproducts.{w} C]
    [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {n : ℕ} {b x : B}
    (hx : x ∈ (trivializationAt F (AssociatedBundle G P F) b).baseSet)
    (h : Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (Bundle.Trivialization.fiberInclusion (F := TopCat.of F) (p := projHom G P F)
        (trivializationAt F (AssociatedBundle G P F) b) hx) n)) (p : TotalSpace G P) :
    Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (fiberInclusion G F p)) n) := by
  rwa [trivialization_fiberInclusion_trivializationAt hx,
    singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined _ p)] at h

variable {k : Type w} [CommRing k] {ι : ℕ → Type u} [∀ d, DecidableEq (ι d)]
  [∀ d, Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) d).obj
    (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of F))]

/-- **The Leray–Hirsch theorem for an associated bundle.** Let `P` be a principal `G`-bundle over a
compact base `B` and `F` a space with a continuous action of `G` whose homology `H_d(F; k)` is
projective, and finitely generated for `d ≤ n`. Let `e d : ι d → Hᵈ(P ×_G F; k)` be families of
classes which, for every frame `p` and every `d ≤ n`, restrict along the fibre inclusion
`v ↦ [p, v]` to a basis of `Hᵈ(F; k)`. Then the Leray–Hirsch map
`⨁_{d + q = m} ⨁_{i : ι d} H^q(B; k) ⟶ Hᵐ(P ×_G F; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`,
is bijective in every degree `m ≤ n`. -/
theorem lerayHirsch_bijective_of_forall_fiberInclusion [CompactSpace B] (n : ℕ)
    (hF : ∀ d ≤ n, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of F)))
    (e : ∀ d, ι d → (TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (he : ∀ (p : TotalSpace G P), ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (fiberInclusion G F p)) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F p)) d (e d i))) :
    ∀ m ≤ n, Function.Bijective (TopCat.lerayHirsch (projHom G P F) m e) := by
  -- Finitely many preferred charts cover the compact base.
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b ↦ (trivializationAt G P b).baseSet) (fun b ↦ (trivializationAt G P b).open_baseSet)
    fun b _ ↦ Set.mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt G P b⟩
  refine TopCat.lerayHirsch_bijective_of_trivializations (p := projHom G P F) e s
    (fun b ↦ trivializationAt F (AssociatedBundle G P F) b) ?_ n hF fun b _ x hx d hd ↦ ?_
  · simpa only [baseSet_trivializationAt, Set.univ_subset_iff] using hs
  · rw [trivialization_fiberInclusion_trivializationAt hx]
    exact he _ d hd

/-- **The Leray–Hirsch theorem for an associated bundle with a path-connected principal total
space.** Let `P` be a principal `G`-bundle over a compact base whose total space is path connected,
and `F` a space with a continuous action of `G` whose homology `H_d(F; k)` is projective, and
finitely generated for `d ≤ n`. If the classes `e d : ι d → Hᵈ(P ×_G F; k)` restrict, along the
fibre inclusion `v ↦ [p₀, v]` of one frame `p₀` and for every `d ≤ n`, to a basis of `Hᵈ(F; k)`,
then the Leray–Hirsch map `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}` is bijective in every degree
`m ≤ n`. -/
theorem lerayHirsch_bijective_of_fiberInclusion [CompactSpace B]
    [PathConnectedSpace (TotalSpace G P)] (n : ℕ)
    (hF : ∀ d ≤ n, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of F)))
    (e : ∀ d, ι d → (TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (p₀ : TotalSpace G P)
    (he : ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (fiberInclusion G F p₀)) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F p₀)) d (e d i))) :
    ∀ m ≤ n, Function.Bijective (TopCat.lerayHirsch (projHom G P F) m e) :=
  lerayHirsch_bijective_of_forall_fiberInclusion n hF e fun p d hd ↦ by
    rw [singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined p p₀)]
    exact he d hd

/-- **The Leray–Hirsch theorem when every class of the fibre extends.** Let `P` be a principal
`G`-bundle over a compact base whose total space is path connected, and `F` a space with a
continuous action of `G` whose homology `H_d(F; k)` is projective. Suppose that restriction along
the fibre inclusion `v ↦ [p₀, v]` of one frame `p₀` is surjective on cohomology. Then every family
of classes `b d : ι d → Hᵈ(F; k)` has lifts `e d` to classes of `P ×_G F` for which the
Leray–Hirsch map `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}` is bijective in every degree `m` such that,
for `d ≤ m`, the homology `H_d(F; k)` is finitely generated and `b d` is a basis of `Hᵈ(F; k)`. -/
theorem exists_lerayHirsch_bijective_of_surjective [CompactSpace B]
    [PathConnectedSpace (TotalSpace G P)]
    (b : ∀ d, ι d → (TopCat.of F).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) d)
    (p₀ : TotalSpace G P)
    (hsurj : ∀ d, Function.Surjective (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := 𝟙_ (ModuleCat.{w} k))
      (TopCat.ofHom (fiberInclusion G F p₀)) d)) :
    ∃ e : ∀ d, ι d → (TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d,
      (∀ d i, TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F p₀)) d
        (e d i) = b d i) ∧
      ∀ m, (∀ d ≤ m, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of F))) →
        (∀ d ≤ m, LinearIndependent k (b d) ∧ ⊤ ≤ Submodule.span k (Set.range (b d))) →
        Function.Bijective (TopCat.lerayHirsch (projHom G P F) m e) := by
  refine ⟨fun d i ↦ Function.surjInv (hsurj d) (b d i),
    fun d i ↦ Function.surjInv_eq (hsurj d) (b d i),
    fun m hF hb ↦ lerayHirsch_bijective_of_fiberInclusion m hF _ p₀ (fun d hd ↦ ?_) m le_rfl⟩
  simp only [Function.surjInv_eq (hsurj d)]
  exact hb d hd

end TauCeti.AssociatedBundle
