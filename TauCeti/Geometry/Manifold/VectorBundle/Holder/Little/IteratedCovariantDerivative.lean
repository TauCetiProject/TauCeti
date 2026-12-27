/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.ParallelTransport
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Characterization
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.CovariantDerivative
import TauCeti.Topology.VectorBundle.Riemannian.ContinuousMultilinearMap

/-!
# Little Hölder sections through iterated covariant derivatives

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary, let `∇ᵀ` and `∇` be smooth connections on `TM` and `V`, and let `∇ʲs` be
the `j`-th covariant derivative of a section `s` of `V`, a section of the bundle `Mult^j(TM, V)` of
`V`-valued covariant tensors of rank `j` (`CovariantDerivative.iteratedCovariantDerivative`). This
file characterizes the little Hölder space `h^{k,α}(V)`, the closure of the smooth sections in
`C^{k,α}(V)`, through these derivatives, for `α < 1`:

* `s ∈ C^{k+j,α}(V)` lies in `h^{k+j,α}(V)` exactly when `∇ʲs` lies in `h^{k,α}(Mult^j(TM, V))`
  (`TauCeti.HolderSection.mem_littleHolder_iff_of_toSection_eq_iteratedCovariantDerivative`);
* `s ∈ C^{k,α}(V)` lies in `h^{k,α}(V)` exactly when the difference of `∇ᵏs` from its parallel
  transport along a curve of length `ℓ` is `o(ℓ ^ α)`, uniformly over all curves
  (`TauCeti.HolderSection.mem_littleHolder_iff_forall_exists_hasParallelIncrementLE`).

So the small-scale `α`-Hölder modulus of the `k`-th derivatives may be measured without charts, by a
Riemannian metric on `M`, a fibre norm on `V`, and connections on `TM`, `V` and `Mult^k(TM, V)`.
Since membership in `h^{k,α}(V)` involves none of these, the vanishing of the modulus does not
depend on them; for the connections this is
`TauCeti.HolderSection.forall_exists_hasParallelIncrementLE_iff_of_connections`.

## The argument

In an atlas with convex chart images, `∇ʲ⁺¹s` is read, up to the constant isometry which uncurries
the first variable, as the covariant derivative of `∇ʲs` for the induced connection on
`Mult^j(TM, V)` (`CovariantDerivative.coord_totalCovariantDerivative`). A constant isomorphism of
the model fibre identifies little Hölder sections
(`TauCeti.HolderSection.mem_littleHolder_iff_of_coord_eq_equiv_apply`), and a connection detects
them (`IsCovariantDerivativeOn.holderL_mem_littleHolder_iff`), so the first statement follows by
induction on `j`. The little Hölder space does not depend on the atlas
(`TauCeti.HolderSection.atlasEquiv_mem_littleHolder_iff`), so convexity may be assumed. The second
statement is the case `k = 0` of the first together with the characterization of `h^{0,α}` by
parallel transport
(`TauCeti.HolderSection.mem_littleHolder_zero_iff_forall_exists_hasParallelIncrementLE`), applied to
`Mult^k(TM, V)` with its operator norms.

## Main results

* `TauCeti.HolderSection.mem_littleHolder_iff_of_toSection_eq_totalCovariantDerivative`: the total
  covariant derivative detects little Hölder tensor fields.
* `TauCeti.HolderSection.mem_littleHolder_iff_of_toSection_eq_iteratedCovariantDerivative`: the
  `j`-th covariant derivative detects little Hölder sections.
* `TauCeti.HolderSection.mem_littleHolder_iff_forall_exists_hasParallelIncrementLE`: little
  `C^{k,α}` sections through parallel transport of the `k`-th covariant derivative.
* `TauCeti.HolderSection.forall_exists_hasParallelIncrementLE_iff_of_connections`: the condition on
  parallel transport does not depend on the connections.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4, for total covariant derivatives and parallel transport.
-/

public section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas CovariantDerivative
open scoped Manifold ContDiff NNReal

universe u

namespace TauCeti.HolderSection

section Detection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
  {A : FiniteBundleAtlas E M F V} {j k : ℕ} {α : ℝ≥0}

/-- The case of an atlas with convex chart images of
`TauCeti.HolderSection.mem_littleHolder_iff_of_toSection_eq_totalCovariantDerivative`. -/
private theorem mem_littleHolder_iff_totalCovariantDerivative_of_convex
    (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α < 1)
    {w : HolderSection (A.tangentMultilinear j) (k + 1) α}
    {v : HolderSection (A.tangentMultilinear (j + 1)) k α}
    (hv : toSection v = totalCovariantDerivative covT cov j (toSection w)) :
    v ∈ littleHolder (A.tangentMultilinear (j + 1)) k α ↔
      w ∈ littleHolder (A.tangentMultilinear j) (k + 1) α := by
  have hcov := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
  have hs : ContMDiffCovariantDerivative (covT.continuousMultilinearMap (Fin j) cov) (k + 1) :=
    mod_cast contMDiffCovariantDerivative_continuousMultilinearMap covT cov (k + 1)
  have hconv' := convex_image_tangentMultilinear j hconv
  rw [← hcov.holderL_mem_littleHolder_iff hs.contMDiff (A.tangentMultilinear j) hconv' hα]
  -- The charts of both tensor atlases are those of `A`, so their index types are `Fin A.n`.
  exact mem_littleHolder_iff_of_coord_eq_equiv_apply (A := (A.tangentMultilinear j).tangentHom)
    (B := A.tangentMultilinear (j + 1)) hα (Equiv.refl (Fin A.n))
    (A.image_tangentMultilinear_succ j)
    (fun _ ↦ (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) ↦ E) F).symm.toContinuousLinearEquiv)
    fun i y hy ↦ by
      rw [hv, hcov.toSection_holderL]
      exact coord_totalCovariantDerivative covT cov A _ i
        ((A.image_tangentMultilinear (j + 1) i).le hy)

/-- **Little Hölder tensor fields are detected by the total covariant derivative.** For smooth
connections and `α < 1`, let `w` be a `C^{k+1,α}` section of `Mult^j(TM, V)`. Its total covariant
derivative, as an element `v` of `C^{k,α}(Mult^(j+1)(TM, V))`, is a little Hölder section if and
only if `w` is one. The derivative always has `C^{k,α}` readings, by
`CovariantDerivative.memHolderSection_totalCovariantDerivative`. -/
theorem mem_littleHolder_iff_of_toSection_eq_totalCovariantDerivative (hα : α < 1)
    {w : HolderSection (A.tangentMultilinear j) (k + 1) α}
    {v : HolderSection (A.tangentMultilinear (j + 1)) k α}
    (hv : toSection v = totalCovariantDerivative covT cov j (toSection w)) :
    v ∈ littleHolder (A.tangentMultilinear (j + 1)) k α ↔
      w ∈ littleHolder (A.tangentMultilinear j) (k + 1) α := by
  -- Pass to an atlas with convex chart images, which leaves the underlying sections unchanged.
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨B, hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
  rw [← atlasEquiv_mem_littleHolder_iff (B := B.tangentMultilinear j) hα.le (hn (k + 1)),
    ← atlasEquiv_mem_littleHolder_iff (B := B.tangentMultilinear (j + 1)) hα.le (hn k)]
  exact mem_littleHolder_iff_totalCovariantDerivative_of_convex covT cov hconv hα
    (by rw [toSection_atlasEquiv, toSection_atlasEquiv, hv])

/-- **Little Hölder sections are detected by the iterated covariant derivatives.** For smooth
connections and `α < 1`, let `w` be an element of `C^{m,α}(V)` with `m = k + j`. Its `j`-th
covariant derivative, as an element `v` of `C^{k,α}(Mult^j(TM, V))`, lies in the little Hölder space
`h^{k,α}(Mult^j(TM, V))` if and only if `w` lies in `h^{m,α}(V)`. The derivative always has
`C^{k,α}` readings, by `CovariantDerivative.memHolderSection_iteratedCovariantDerivative`. -/
theorem mem_littleHolder_iff_of_toSection_eq_iteratedCovariantDerivative (hα : α < 1) {m : ℕ}
    (hm : m = k + j) {w : HolderSection A m α} {v : HolderSection (A.tangentMultilinear j) k α}
    (hv : toSection v = iteratedCovariantDerivative covT cov j (toSection w)) :
    v ∈ littleHolder (A.tangentMultilinear j) k α ↔ w ∈ littleHolder A m α := by
  induction j generalizing k with
  | zero =>
    subst hm
    exact mem_littleHolder_iff_of_coord_eq_equiv_apply (A := A) (B := A.tangentMultilinear 0) hα
      (Equiv.refl (Fin A.n)) (A.image_tangentMultilinear 0)
      (fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv)
      fun i y hy ↦ by
        rw [hv]
        exact coord_iteratedCovariantDerivative_zero covT cov A _ i
          ((A.image_tangentMultilinear 0 i).le hy)
  | succ j ih =>
    have hm' : m = k + 1 + j := by omega
    -- The `j`-th covariant derivative, as an element of `C^{k+1,α}(Mult^j(TM, V))`.
    let w' : HolderSection (A.tangentMultilinear j) (k + 1) α :=
      ofSection (iteratedCovariantDerivative covT cov j (toSection w))
        (memHolderSection_iteratedCovariantDerivative covT cov hα.le
          (hm' ▸ memHolderSection_toSection w))
    have hw' : toSection w' = iteratedCovariantDerivative covT cov j (toSection w) :=
      toSection_ofSection _ _
    rw [mem_littleHolder_iff_of_toSection_eq_totalCovariantDerivative covT cov hα (w := w')
      (by rw [hv, hw', iteratedCovariantDerivative_succ])]
    exact ih hm' hw'

end Detection

section ParallelTransport

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {k : ℕ} {α : ℝ≥0}

/-- **Little `C^{k,α}` sections through parallel transport of the `k`-th covariant derivative.** Let
`covT` and `cov` be smooth connections on `TM` and on a bundle `V` with a continuous fibre norm, let
`cov'` be any continuous connection on the bundle `Mult^k(TM, V)` with its operator norms, for
instance the one induced by `covT` and `cov`, and let `α < 1`. A `C^{k,α}` section `u` is a little
Hölder section exactly when the difference of `∇ᵏu` from its parallel transport along a curve of
length `ℓ` is `o(ℓ ^ α)`, uniformly over all curves.

The right-hand side does not mention the finite atlas `A`, and the left-hand side mentions neither
the connections nor the metrics, so the condition is independent of all these choices. -/
theorem mem_littleHolder_iff_forall_exists_hasParallelIncrementLE (hα : α < 1)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
    (cov' : CovariantDerivative 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    [ContMDiffCovariantDerivative cov' 0] {w : HolderSection A k α} :
    w ∈ littleHolder A k α ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      cov'.HasParallelIncrementLE α ε δ
        (iteratedCovariantDerivative covT cov k (toSection w)) := by
  let v : HolderSection (A.tangentMultilinear k) 0 α :=
    ofSection (iteratedCovariantDerivative covT cov k (toSection w))
      (memHolderSection_iteratedCovariantDerivative covT cov hα.le
        ((zero_add k).symm ▸ memHolderSection_toSection w))
  have hv : toSection v = iteratedCovariantDerivative covT cov k (toSection w) :=
    toSection_ofSection _ _
  rw [← mem_littleHolder_iff_of_toSection_eq_iteratedCovariantDerivative covT cov hα
    (zero_add k).symm hv, ← hv]
  exact mem_littleHolder_zero_iff_forall_exists_hasParallelIncrementLE
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A := A.tangentMultilinear k) (cov := cov') hα

/-- **Independence of the connections.** For `α < 1` and a `C^{k,α}` section `u`, the condition that
the difference of `∇ᵏu` from its parallel transport along curves of length `ℓ` is `o(ℓ ^ α)` does
not depend on the smooth connections on `TM` and `V` defining `∇ᵏ`, nor on the continuous connection
on `Mult^k(TM, V)` defining the parallel transport. -/
theorem forall_exists_hasParallelIncrementLE_iff_of_connections (hα : α < 1)
    (covT₁ covT₂ : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov₁ cov₂ : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT₁ ∞] [ContMDiffCovariantDerivative covT₂ ∞]
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (cov₁' cov₂' : CovariantDerivative 𝓘(ℝ, E)
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    [ContMDiffCovariantDerivative cov₁' 0] [ContMDiffCovariantDerivative cov₂' 0]
    {u : ∀ x, V x} (hu : A.MemHolderSection k α u) :
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        cov₁'.HasParallelIncrementLE α ε δ (iteratedCovariantDerivative covT₁ cov₁ k u)) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        cov₂'.HasParallelIncrementLE α ε δ (iteratedCovariantDerivative covT₂ cov₂ k u) := by
  obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 hu
  rw [← mem_littleHolder_iff_forall_exists_hasParallelIncrementLE hα covT₁ cov₁ cov₁',
    mem_littleHolder_iff_forall_exists_hasParallelIncrementLE hα covT₂ cov₂ cov₂']

end ParallelTransport

end TauCeti.HolderSection
