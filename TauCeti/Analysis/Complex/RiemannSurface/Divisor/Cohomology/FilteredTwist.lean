/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
public import TauCeti.Topology.Sheaves.Cech.DisjointUnion
import TauCeti.Algebra.Homology.ShortComplex.Basic
import TauCeti.Topology.Sheaves.Cech.LongExactSequence

/-!
# High twists of filtered sheaves on compact Riemann surfaces

For a bundle filtered by subbundles with successive quotients `𝒪(Aᵢ)`, twisting the
filtration by `𝒪(nD)` gives successive quotients `𝒪(Aᵢ + nD)`. The vanishing argument only
needs these exact sequences of sheaves. They need neither split nor be exact on global sections.

* `TauCeti.RiemannSurface.HasTwistedDivisorFiltration` records the successive extensions.
* `TauCeti.RiemannSurface.HasTwistedDivisorFiltration.single` gives the length-one filtration
  of a family of twisted divisor sheaves.
* `TauCeti.RiemannSurface.HasTwistedDivisorFiltration.of_iso` transports a filtration along
  an isomorphism at each twist.
* `TauCeti.RiemannSurface.HasTwistedDivisorFiltration.eventually_isZero_cechCohomology_one`
  gives vanishing of first Čech cohomology for large twists by a divisor of positive degree.
* `TauCeti.RiemannSurface.eventually_isZero_cechCohomology_one_sigma` allows different
  filtration lengths and twisting divisors on the components of a finite disjoint union.
-/

public section

open CategoryTheory Limits Filter TopologicalSpace Topology
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A finite filtration of a family of sheaves with successive quotients of the form
`𝒪(A + nD)`. Each step uses a single divisor `A` for all `n`, while the extension class
can vary with `n`. -/
inductive HasTwistedDivisorFiltration (D : WeilDivisor X) :
    (ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)) → Prop where
  /-- The empty filtration of a family of zero sheaves. -/
  | zero {F : ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}
      (h : ∀ n, IsZero (F n)) : HasTwistedDivisorFiltration D F
  /-- Adjoin a twisted divisor sheaf as the last quotient. -/
  | step {F G : ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}
      (prev : HasTwistedDivisorFiltration D F) (A : WeilDivisor X)
      (f : ∀ n, F n ⟶ G n) (g : ∀ n, G n ⟶ divisorSheaf (A + n • D))
      (w : ∀ n, f n ≫ g n = 0)
      (exactSeq : ∀ n, (ShortComplex.mk (f n) (g n) (w n)).ShortExact) :
      HasTwistedDivisorFiltration D G

/-- Transport a filtration along a family of isomorphisms by replacing its last term. -/
theorem HasTwistedDivisorFiltration.of_iso {D : WeilDivisor X}
    {F G : ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}
    (h : HasTwistedDivisorFiltration D F) (e : ∀ n, F n ≅ G n) :
    HasTwistedDivisorFiltration D G := by
  cases h with
  | zero h => exact .zero fun n ↦ (h n).of_iso (e n).symm
  | step prev A f g w exactSeq =>
    let S := fun n ↦ ShortComplex.mk (f n) (g n) (w n)
    let T := fun n ↦ (S n).transportX₂ (e n)
    exact .step prev A (fun n ↦ (T n).f) (fun n ↦ (T n).g) (fun n ↦ (T n).zero)
      fun n ↦ ShortComplex.shortExact_of_iso ((S n).transportX₂Iso (e n)) (exactSeq n)

open scoped ZeroObject in
/-- The family `𝒪(A + nD)` has a length-one filtration with itself as the quotient. -/
theorem HasTwistedDivisorFiltration.single {D : WeilDivisor X} (A : WeilDivisor X) :
    HasTwistedDivisorFiltration D (fun n ↦ divisorSheaf (A + n • D)) := by
  refine .step (F := fun _ ↦ 0) (.zero fun _ ↦ isZero_zero _) A (fun _ ↦ 0)
    (fun _ ↦ 𝟙 _) (fun _ ↦ zero_comp) ?_
  intro n
  exact (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero _) (by infer_instance)).shortExact

/-- High twists of a filtered sheaf on a compact connected Hausdorff Riemann surface have
vanishing first cohomology when the twisting divisor has positive degree. -/
theorem HasTwistedDivisorFiltration.eventually_isZero_cechCohomology_one
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {D : WeilDivisor X} {F : ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}
    (h : HasTwistedDivisorFiltration D F) (hD : 0 < WeilDivisor.degree D) :
    ∀ᶠ n in atTop, IsZero
      ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj (F n).obj) := by
  induction h with
  | zero h =>
    exact Eventually.of_forall fun n ↦
      (sheafToPresheaf _ _ ⋙ cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).map_isZero (h n)
  | step _ A _ _ _ exactSeq ih =>
    filter_upwards [ih, eventually_gt_atTop (2 * (analyticGenus X : ℤ) - 2 -
      WeilDivisor.degree A).toNat] with n hn hdeg
    have hz : IsZero (divisorCechCohomology (A + n • D) 1) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      apply subsingleton_divisorCechCohomology_one_of_degree_gt
      have hle : (n : ℤ) ≤ n * WeilDivisor.degree D :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.add_one_le_of_lt hD)
      rw [map_add, map_nsmul, nsmul_eq_mul]
      omega
    exact ((exactSeq n).cechCohomology_exact₂ 1).isZero_X₂ (hn.eq_of_src _ _) (hz.eq_of_tgt _ _)

/-- On a finite union of compact connected Hausdorff Riemann surfaces, a single threshold
works for all components, including those with zero sheaf. The restrictions may have
different filtration lengths. -/
theorem eventually_isZero_cechCohomology_one_sigma {ι : Type} [Finite ι] {Y : ι → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace ℂ (Y i)]
    [∀ i, IsManifold 𝓘(ℂ) 1 (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, ConnectedSpace (Y i)]
    (F : ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (Σ i, Y i)))
    {G : ∀ i, ℕ → TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (Y i))}
    (e : ∀ (i : ι) (n : ℕ), (IsOpenEmbedding.functor (f := TopCat.ofHom
      ⟨(Sigma.mk i : Y i → Σ i, Y i), continuous_sigmaMk⟩)
      IsOpenEmbedding.sigmaMk).op ⋙ (F n).obj ≅ (G i n).obj)
    {D : ∀ i, WeilDivisor (Y i)} (h : ∀ i, HasTwistedDivisorFiltration (D i) (G i))
    (hD : ∀ i, 0 < WeilDivisor.degree (D i)) :
    ∀ᶠ n in atTop, IsZero
      ((cechCohomology (TopCat.of (Σ i, Y i)) (ModuleCat.{0} ℂ) 1).obj (F n).obj) := by
  filter_upwards [eventually_all.mpr fun i ↦
    (h i).eventually_isZero_cechCohomology_one (hD i)] with n hn
  exact isZero_cechCohomology_one_sigma (F n) fun i ↦ (hn i).of_iso
    ((cechCohomology (TopCat.of (Y i)) (ModuleCat.{0} ℂ) 1).mapIso (e i n))

end TauCeti.RiemannSurface
