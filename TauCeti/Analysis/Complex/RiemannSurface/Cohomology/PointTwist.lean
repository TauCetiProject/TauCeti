/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.FiniteDimensional
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.FiniteDimensional
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.PointTwist
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Iterate
public import TauCeti.Topology.Sheaves.Cech.Skyscraper.Quotient

/-!
# The point-twist cohomology sequence of a holomorphic bundle

Let `V` be a holomorphic vector bundle with model fibre `F` on a compact Hausdorff Riemann
surface `X`, and let `p : X`. The point-twist short exact sequence
`0 → 𝒪(V) → 𝒪(V(p)) → V(p)_p → 0`
(`TauCeti.holomorphicSectionSheaf.pointTwistSequence_shortExact`), whose first map is
multiplication by the canonical section of `𝒪(p)` and whose last term is the skyscraper with the
fibre of `V(p)` at `p`, gives the six-term exact sequence

`0 → H⁰(V) → H⁰(V(p)) → V(p)_p → H¹(V) → H¹(V(p)) → 0`.

Here `H⁰` is the space of global holomorphic sections, `Hⁿ` is cover-colimit Čech cohomology
(`TauCeti.holomorphicSectionCechCohomology`), the map to the fibre is evaluation at `p`, and the
sequence ends because a skyscraper has no positive Čech cohomology. The sequence and its
dimension consequences are those of any short exact sequence of sheaves ending in a skyscraper
(`CategoryTheory.ShortComplex.ShortExact.skyscraperConnecting`). Consequently `H¹(V(p))` is
finite-dimensional exactly when `H¹(V)` is (for `F` finite-dimensional), in which case
`h¹(V(p)) ≤ h¹(V)` and twisting at a point raises `h⁰ - h¹` by the rank `dim F`.

Iterating along the staircase `V(p), V(2p), V(3p), …` (`TauCeti.iteratedPointTwistCore`) raises
`h⁰ - h¹` by `dim F` at every step, while `h⁰ - h¹ ≤ h⁰`. Hence `V((n + 1) p)` has a nonzero
global holomorphic section as soon as `n ≥ h¹(V)` and `F ≠ 0`. For a holomorphic line bundle `L`,
where `H¹(L)` is always finite-dimensional
(`TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one`), this is a
nonzero section of `L` that is holomorphic away from `p` with a pole of finite order at `p`:
the first step of Riemann–Roch for arbitrary holomorphic line bundles (Forster, §16).

When the model fibre is complete and the initial first cohomology is finite-dimensional,
the maps on first cohomology eventually become bijective. Consequently, if the dual spaces
embed compatibly in a common space with trivial intersection, first cohomology eventually
vanishes (`eventually_subsingleton_one_iteratedPointTwist_of_iInter_range`).

## Main definitions

* `TauCeti.holomorphicSectionCechCohomology.pointTwistMap`: the map `Hⁿ(V) → Hⁿ(V(p))`.
* `TauCeti.holomorphicSectionCechCohomology.pointTwistConnecting`: the connecting map
  `V(p)_p → H¹(V)`.

## Main results

* `TauCeti.holomorphicSectionCechCohomology.exact_pointTwistInclusion_sectionEval`,
  `exact_sectionEval_pointTwistConnecting`, `exact_pointTwistConnecting_pointTwistMap` and
  `pointTwistMap_one_surjective` (in `TauCeti.holomorphicSectionCechCohomology`): exactness of the
  six-term sequence.
* `TauCeti.holomorphicSectionCechCohomology.finiteDimensional_one_pointTwist_iff` and
  `finrank_one_pointTwist_le` (in `TauCeti.holomorphicSectionCechCohomology`): finiteness of `H¹`
  does not change under a point twist, and `h¹` does not increase.
* `TauCeti.holomorphicSectionCechCohomology.finrank_pointTwist_euler_characteristic`:
  `h⁰(V(p)) - h¹(V(p)) = h⁰(V) - h¹(V) + dim F`.
* `TauCeti.holomorphicSectionCechCohomology.finrank_iteratedPointTwist_euler_characteristic`:
  `h⁰(V((n + 1) p)) - h¹(V((n + 1) p)) = h⁰(V) - h¹(V) + (n + 1) dim F`.
* `TauCeti.holomorphicSectionCechCohomology.exists_ne_zero_iteratedPointTwist` and
  `exists_ne_zero_iteratedPointTwist_of_finrank_eq_one` (in
  `TauCeti.holomorphicSectionCechCohomology`): the staircase reaches a nonzero global section.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Module Opposite TopologicalSpace TauCeti.Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicSectionCechCohomology

open holomorphicSectionSheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ω F V 𝓘(ℂ)] (p : X)

local instance : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance

/-! ### The six-term sequence -/

/-- The map `Hⁿ(X, 𝒪(V)) → Hⁿ(X, 𝒪(V(p)))` induced by multiplication by the canonical section of
`𝒪(p)`. -/
def pointTwistMap (n : ℕ) :
    holomorphicSectionCechCohomology 𝓘(ℂ) F V n →ₗ[ℂ]
      holomorphicSectionCechCohomology 𝓘(ℂ) F (pointTwistCore F V p).Fiber n :=
  ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map
    (pointTwistInclusion F V p).hom).hom

/-- The map on cohomology is induced by the point-twist inclusion of sheaves. -/
theorem pointTwistMap_def (n : ℕ) :
    pointTwistMap F V p n = ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map
      (pointTwistInclusion F V p).hom).hom :=
  (rfl)

open Classical in
private theorem shortExact [CompleteSpace F] :
    (ShortComplex.mk (pointTwistInclusion F V p)
      (evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p)
      (pointTwistInclusion_evaluationToSkyscraper F V p)).ShortExact := by
  rw [← pointTwistSequence_def]
  exact pointTwistSequence_shortExact F V p

/-- A global section of `V(p)` is the product of a global section of `V` with the canonical
section of `𝒪(p)` exactly when it vanishes at `p`. -/
theorem exact_pointTwistInclusion_sectionEval [CompleteSpace F] :
    Function.Exact ((pointTwistInclusion F V p).hom.app (op ⊤))
      (sectionEval 𝓘(ℂ) F (pointTwistCore F V p).Fiber ⊤ p (Opens.mem_top p)) := by
  classical
  have he := (shortExact F V p).exact_app_top_skyscraper
  rwa [evaluationToSkyscraper_app_top_comp_skyscraperSheafGlobalSectionsIso_hom,
    ModuleCat.hom_ofHom] at he

variable [CompactSpace X] [T2Space X]

open Classical in
/-- The connecting map of the point-twist sequence. It sends a prescribed value at `p` of a
section of `V(p)` to its obstruction in `H¹(X, 𝒪(V))` to being the value of a global holomorphic
section of `V(p)`. -/
def pointTwistConnecting [CompleteSpace F] :
    (pointTwistCore F V p).Fiber p →ₗ[ℂ] holomorphicSectionCechCohomology 𝓘(ℂ) F V 1 :=
  (shortExact F V p).skyscraperConnecting

open Classical in
/-- The point-twist connecting map is the connecting map of the point-twist short exact sequence
`TauCeti.holomorphicSectionSheaf.pointTwistSequence_shortExact`, whose last term is the fibre
skyscraper. -/
theorem pointTwistConnecting_def [CompleteSpace F] :
    pointTwistConnecting F V p =
      (ShortComplex.shortExact_of_iso (eqToIso (pointTwistSequence_def F V p))
        (pointTwistSequence_shortExact F V p)).skyscraperConnecting :=
  (rfl)

/-- A value at `p` is the value of a global holomorphic section of `V(p)` exactly when its
point-twist obstruction in `H¹(X, 𝒪(V))` vanishes. -/
theorem exact_sectionEval_pointTwistConnecting [CompleteSpace F] :
    Function.Exact (sectionEval 𝓘(ℂ) F (pointTwistCore F V p).Fiber ⊤ p (Opens.mem_top p))
      (pointTwistConnecting F V p) := by
  classical
  have he := (shortExact F V p).exact_skyscraperConnecting
  rwa [evaluationToSkyscraper_app_top_comp_skyscraperSheafGlobalSectionsIso_hom,
    ModuleCat.hom_ofHom] at he

/-- The kernel of `H¹(X, 𝒪(V)) → H¹(X, 𝒪(V(p)))` consists exactly of the point-twist
obstructions. -/
theorem exact_pointTwistConnecting_pointTwistMap [CompleteSpace F] :
    Function.Exact (pointTwistConnecting F V p) (pointTwistMap F V p 1) := by
  classical
  exact (shortExact F V p).exact_skyscraperConnecting_cechCohomology_map

/-- The point-twist sequence ends at `H¹(X, 𝒪(V(p)))`: the fibre skyscraper has no positive
Čech cohomology. -/
theorem pointTwistMap_one_surjective [CompleteSpace F] :
    Function.Surjective (pointTwistMap F V p 1) := by
  classical
  exact (shortExact F V p).cechCohomology_map_one_surjective

/-- Twisting at a point does not increase `h¹`: `h¹(V(p)) ≤ h¹(V)` when `H¹(X, 𝒪(V))` is
finite-dimensional. -/
theorem finrank_one_pointTwist_le [CompleteSpace F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] :
    finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F (pointTwistCore F V p).Fiber 1) ≤
      finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) :=
  LinearMap.finrank_le_finrank_of_surjective (pointTwistMap_one_surjective F V p)

/-- For a bundle with complete model fibre, finite-dimensionality of `H¹(X, 𝒪(V))`
implies finite-dimensionality of `H¹(X, 𝒪(V(p)))`. -/
instance finiteDimensional_one_pointTwist [CompleteSpace F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F (pointTwistCore F V p).Fiber 1) :=
  Module.Finite.of_surjective _ (pointTwistMap_one_surjective F V p)

/-- Along the staircase, the first cohomology `H¹(X, 𝒪(V((n + 1) p)))` stays finite-dimensional
when `H¹(X, 𝒪(V))` is. -/
instance finiteDimensional_iteratedPointTwist [CompleteSpace F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] (n : ℕ) :
    FiniteDimensional ℂ
      (holomorphicSectionCechCohomology 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber 1) := by
  induction n with
  | zero =>
    rw [iteratedPointTwistCore_zero]
    infer_instance
  | succ n ih =>
    rw [iteratedPointTwistCore_succ]
    infer_instance

/-- **Stabilization of first cohomology.** Once the nonincreasing dimensions reach their
minimum, every further point twist induces an isomorphism on first cohomology. -/
theorem eventually_bijective_pointTwistMap_one_iteratedPointTwist [CompleteSpace F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] :
    ∀ᶠ n in Filter.atTop, Function.Bijective
      (pointTwistMap F (iteratedPointTwistCore F V p n).Fiber p 1) := by
  let d (n : ℕ) := finrank ℂ
    (holomorphicSectionCechCohomology 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber 1)
  have hd : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    unfold d
    rw [iteratedPointTwistCore_succ]
    exact finrank_one_pointTwist_le F _ p
  obtain ⟨m, hm⟩ := WellFoundedLT.antitone_chain_condition hd
  refine Filter.eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩
  have he : d n = d (n + 1) := (hm n hn).symm.trans (hm (n + 1) (hn.trans n.le_succ))
  unfold d at he
  rw [iteratedPointTwistCore_succ] at he
  have hs := pointTwistMap_one_surjective F (iteratedPointTwistCore F V p n).Fiber p
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).2 hs, hs⟩

/-- **Vanishing criterion for high point twists.** Embed the duals of the first cohomology
groups compatibly in a common space. If their images have at most one point in common,
first cohomology eventually vanishes. In the Serre duality picture the common space is the
space of sections of the canonical bundle tensored with the dual bundle, and the images
impose successively higher orders of vanishing at `p`. -/
theorem eventually_subsingleton_one_iteratedPointTwist_of_iInter_range [CompleteSpace F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] {A : Type*}
    (ι : ∀ n : ℕ, Dual ℂ
      (holomorphicSectionCechCohomology 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber 1) ↪ A)
    (hι : ∀ n, Set.range (ι (n + 1)) = Set.range fun φ ↦
      ι n ((pointTwistMap F (iteratedPointTwistCore F V p n).Fiber p 1).dualMap φ))
    (h : (⋂ n, Set.range (ι n)).Subsingleton) :
    ∀ᶠ n in Filter.atTop, Subsingleton
      (holomorphicSectionCechCohomology 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber 1) := by
  have ha : Antitone fun n ↦ Set.range (ι n) := antitone_nat_of_succ_le fun n ↦ by
    rw [hι]
    rintro _ ⟨φ, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (eventually_bijective_pointTwistMap_one_iteratedPointTwist F V p)
  have hs (n : ℕ) (hn : m ≤ n) : Set.range (ι m) ⊆ Set.range (ι n) := by
    induction n, hn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ n hn ih =>
      refine ih.trans ?_
      rw [hι]
      rintro _ ⟨φ, rfl⟩
      obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective (hm n hn).1 φ
      exact ⟨ψ, rfl⟩
  have hsub : Set.range (ι m) ⊆ ⋂ n, Set.range (ι n) :=
    Set.subset_iInter fun n ↦ (le_total m n).elim (hs n) fun hn ↦ ha hn
  refine Filter.eventually_atTop.2 ⟨m, fun n hn ↦ (Module.subsingleton_dual_iff ℂ).mp ?_⟩
  have hr : Set.range (ι n) ⊆ ⋂ i, Set.range (ι i) := (ha hn).trans hsub
  exact ⟨fun x y ↦ (ι n).injective (h (hr ⟨x, rfl⟩) (hr ⟨y, rfl⟩))⟩

/-! ### Dimensions -/

variable [FiniteDimensional ℂ F]

/-- For a finite-rank bundle, `H¹(X, 𝒪(V(p)))` is finite-dimensional exactly when
`H¹(X, 𝒪(V))` is. -/
theorem finiteDimensional_one_pointTwist_iff :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F (pointTwistCore F V p).Fiber 1) ↔
      FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) := by
  classical
  have := FiniteDimensional.completeSpace ℂ F
  have := VectorBundle.finiteDimensional ℂ F (pointTwistCore F V p).Fiber p
  exact (shortExact F V p).finiteDimensional_cechCohomology_one_iff

/-- **The point-twist step of the Euler characteristic.** On a compact Hausdorff Riemann surface,
twisting a finite-rank holomorphic bundle with finite-dimensional `H¹` at a point raises `h⁰ - h¹`
by the rank: `h⁰(V(p)) - h¹(V(p)) = h⁰(V) - h¹(V) + dim F`. -/
theorem finrank_pointTwist_euler_characteristic
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] :
    (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) F (pointTwistCore F V p).Fiber).obj.obj (op ⊤)) :
        ℤ) - finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F (pointTwistCore F V p).Fiber 1) =
      (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) + finrank ℂ F := by
  classical
  have := FiniteDimensional.completeSpace ℂ F
  have := VectorBundle.finiteDimensional ℂ F (pointTwistCore F V p).Fiber p
  rw [(shortExact F V p).finrank_euler_characteristic,
    VectorBundle.finrank_eq ℂ F (pointTwistCore F V p).Fiber p]

/-! ### The staircase -/

/-- **The Euler characteristic along the staircase.** For a finite-rank holomorphic bundle with
finite-dimensional `H¹` on a compact Hausdorff Riemann surface,
`h⁰(V((n + 1) p)) - h¹(V((n + 1) p)) = h⁰(V) - h¹(V) + (n + 1) dim F`. -/
theorem finrank_iteratedPointTwist_euler_characteristic
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] (n : ℕ) :
    (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber).obj.obj
        (op ⊤)) : ℤ) -
        finrank ℂ
          (holomorphicSectionCechCohomology 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber 1) =
      (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) + (n + 1) * finrank ℂ F := by
  have := FiniteDimensional.completeSpace ℂ F
  induction n with
  | zero =>
    rw [iteratedPointTwistCore_zero, finrank_pointTwist_euler_characteristic]
    ring
  | succ n ih =>
    rw [iteratedPointTwistCore_succ, finrank_pointTwist_euler_characteristic, ih]
    push_cast
    ring

/-- **The Riemann–Roch inequality along the staircase.** The global holomorphic sections of
`V((n + 1) p)` have dimension at least `h⁰(V) - h¹(V) + (n + 1) dim F`. -/
theorem le_finrank_iteratedPointTwist
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] (n : ℕ) :
    (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) + (n + 1) * finrank ℂ F ≤
      finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber).obj.obj
        (op ⊤)) := by
  rw [← finrank_iteratedPointTwist_euler_characteristic]
  exact sub_le_self _ (Int.natCast_nonneg _)

/-- **The staircase reaches a nonzero section.** If `F ≠ 0` and `n ≥ h¹(V)`, then `V((n + 1) p)`
has a nonzero global holomorphic section, that is a nonzero section of `V` holomorphic away from
`p` with a pole of order at most `n + 1` at `p`. -/
theorem exists_ne_zero_iteratedPointTwist [Nontrivial F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] {n : ℕ}
    (hn : finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) ≤ n) :
    ∃ s : (holomorphicSectionSheaf 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber).obj.obj (op ⊤),
      s ≠ 0 := by
  have h := le_finrank_iteratedPointTwist F V p n
  have hF : 0 < finrank ℂ F := finrank_pos
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := ℂ)]
  nlinarith

omit [FiniteDimensional ℂ F] in
/-- **Some twist of a holomorphic line bundle has a nonzero section.** For a holomorphic line
bundle `V` on a compact Hausdorff Riemann surface and a point `p`, some twist `V((n + 1) p)` has a
nonzero global holomorphic section: a nonzero section of `V` that is holomorphic away from `p`,
with a pole of order at most `n + 1` at `p`. By `exists_ne_zero_iteratedPointTwist`, `n = h¹(V)`
works. -/
theorem exists_ne_zero_iteratedPointTwist_of_finrank_eq_one (hF : finrank ℂ F = 1) :
    ∃ (n : ℕ) (s : (holomorphicSectionSheaf 𝓘(ℂ) F (iteratedPointTwistCore F V p n).Fiber).obj.obj
      (op ⊤)), s ≠ 0 := by
  have := Module.finite_of_finrank_eq_succ hF
  have := RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one (V := V) hF
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  exact ⟨_, exists_ne_zero_iteratedPointTwist F V p le_rfl⟩

end TauCeti.holomorphicSectionCechCohomology
