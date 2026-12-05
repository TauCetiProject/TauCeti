/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Polar
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Compatible almost complex structures from a Riemannian metric

Let `σ` be a fiberwise nondegenerate smooth two-form on a manifold `M` with a smooth Riemannian
metric `g`. At each point `x`, the polar normalization
`TauCeti.SymplecticForm.polarComplexStructure` of the symplectic form `σ_x` on the inner product
space `(T_x M, g_x)` is an almost complex structure on `T_x M` compatible with `σ_x`: if `A` is the
operator with `g(A u, v) = σ(u, v)`, it is the polar factor `J = A (-A²)^(-1/2)`. This file shows
that these structures depend smoothly on `x`, so that they form a smooth almost complex structure
`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`, compatible with `σ` and orthogonal
for `g`. Since every σ-compact Hausdorff manifold carries a smooth Riemannian metric, every
nondegenerate two-form, in particular every symplectic form, admits a compatible smooth almost
complex structure (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`). Compatible structures
are tame, so the spaces of tame and of compatible smooth almost complex structures are nonempty;
this is the input for choosing the almost complex structures with which pseudoholomorphic curves are
defined.

The construction is natural in the metric: if `g` is the compatible metric `σ(·, J ·)` of a
smooth almost complex structure `J`, the polar normalization of `σ` is `J` itself
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_eq_of_inner_eq`).

It is also natural under maps preserving both the metric and the form: a map between manifolds of
the same dimension whose differentials preserve them is complex linear for the two polar
normalizations
(`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_polarComplexStructure_apply`), and such a
diffeomorphism pulls one polar normalization back to the other
(`TauCeti.SmoothTwoForm.IsNondegenerate.pullback_polarComplexStructure`). This is what produces
almost complex structures invariant under a group of symplectomorphisms: averaging an arbitrary
compatible `J` over the group does not preserve `J² = -1`, but averaging a metric gives an
invariant metric, whose polar normalization is then invariant. For a finite group acting smoothly
by symplectomorphisms, averaging the pullbacks of a smooth metric
(`TauCeti.averageRiemannianMetric`) thus gives a compatible smooth almost complex structure for
which every action map is complex linear
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_mfderiv_smul_apply`). The same holds for
a compact Hausdorff topological group that is a smooth manifold, for instance a compact Lie group,
acting smoothly by symplectomorphisms, averaging against the normalized
Haar measure (`TauCeti.measureAverageRiemannianMetric`)
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_mfderiv_smul_apply_of_compactSpace`).
This invariant compatible structure is the starting point for the local normal forms of compact
Hamiltonian group actions near fixed points and orbits.

Smoothness is the case of the tangent bundle of the smoothness of polar normalizations on any
smooth symplectic vector bundle with a smooth bundle metric
(`TauCeti.Bundle.contMDiff_polarComplexStructure`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`: the polar normalization of a
  nondegenerate smooth two-form for the metric of `M`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply`: at each point it is the
  polar normalization of the form on the tangent space.
* `TauCeti.SmoothTwoForm.IsNondegenerate.compatible_polarComplexStructure`: it is compatible with
  the form.
* `TauCeti.SmoothTwoForm.IsNondegenerate.inner_polarComplexStructure_apply_apply`: it is
  orthogonal for the metric.
* `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_eq_of_inner_eq`: it fixes a
  structure whose compatible metric is the metric of `M`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`: every nondegenerate smooth two-form on
  a σ-compact Hausdorff manifold admits a compatible smooth almost complex structure.
* `TauCeti.SmoothTwoForm.IsNondegenerate.compatible_toContMDiff`: changing the regularity of a
  compatible smooth structure keeps it compatible at every point.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_contMDiff`: so it admits a compatible
  `Cⁿ` almost complex structure for every regularity `n`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_polarComplexStructure_apply`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.pullback_polarComplexStructure`: maps preserving the
  metric and the form intertwine the polar normalizations.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_mfderiv_smul_apply`: a finite group
  acting smoothly by symplectomorphisms preserves some compatible smooth almost complex structure.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_mfderiv_smul_apply_of_compactSpace`:
  so does a compact group, such as a compact Lie group, acting smoothly by symplectomorphisms.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.5 (polar normalization of a symplectic form against an inner
  product) and Section 4.1 (compatible almost complex structures on symplectic manifolds, from a
  Riemannian metric).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  American Mathematical Society, 2012, Section 2.2.
* M. Audin, *Torus Actions on Symplectic Manifolds*, second revised edition, Progress in
  Mathematics 93, Birkhäuser, 2004 (invariant compatible almost complex structures for compact
  group actions).
-/

public section

noncomputable section

open Bundle Module Filter InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

namespace SmoothTwoForm.IsNondegenerate

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The polar normalization of `σ` at `x` for the metric of `M`, as a continuous endomorphism of
`T_x M`. -/
private def polarEnd (h : σ.IsNondegenerate) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap (h.symplecticFormAt x).polarComplexStructure.toLinearMap

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Polar normalization** of a fiberwise nondegenerate smooth two-form `σ` for the metric `g`
of `M`: the smooth almost complex structure whose value at each point `x` is the polar
normalization of `σ_x` for the inner product `g_x`
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply`). It is compatible with `σ`
and orthogonal for `g`. -/
def polarComplexStructure (h : σ.IsNondegenerate) : SmoothAlmostComplexStructure I M where
  toEndomorphism := ⟨polarEnd h, Bundle.contMDiff_polarComplexStructure σ.contMDiff_flat
    h.symplecticFormAt fun x u v ↦ by rw [symplecticFormAt_apply, ← flat_apply]⟩
  square_neg x := by
    ext v
    exact (h.symplecticFormAt x).polarComplexStructure.apply_apply v

/-- At each point, the polar normalization of `σ` is the polar normalization of `σ_x` for the
inner product `g_x`. -/
theorem almostComplexStructureAt_polarComplexStructure (h : σ.IsNondegenerate) (x : M) :
    h.polarComplexStructure.almostComplexStructureAt x =
      (h.symplecticFormAt x).polarComplexStructure :=
  AlmostComplexStructure.toLinearMap_injective <| by
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    -- The endomorphism of `polarComplexStructure` at `x` is `polarEnd h x` by definition, the
    -- continuous version of the pointwise polar normalization.
    change (polarEnd h x).toLinearMap = _
    exact LinearMap.coe_toContinuousLinearMap _

/-- Applying the polar normalization of `σ` at `x` applies the polar normalization of `σ_x` for
the inner product `g_x`. -/
@[simp]
theorem polarComplexStructure_apply (h : σ.IsNondegenerate) (x : M) (v : TangentSpace I x) :
    h.polarComplexStructure x v = (h.symplecticFormAt x).polarComplexStructure v := by
  rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    almostComplexStructureAt_polarComplexStructure]

/-- **The polar normalization is compatible** with the form. -/
theorem compatible_polarComplexStructure (h : σ.IsNondegenerate) :
    σ.Compatible h.polarComplexStructure :=
  h.compatible_iff.2 fun x ↦ by
    rw [almostComplexStructureAt_polarComplexStructure]
    exact (h.symplecticFormAt x).compatible_polarComplexStructure

/-- The polar normalization of `σ` is orthogonal for the metric: `g(J u, J v) = g(u, v)`. -/
theorem inner_polarComplexStructure_apply_apply (h : σ.IsNondegenerate) (x : M)
    (u v : TangentSpace I x) :
    ⟪h.polarComplexStructure x u, h.polarComplexStructure x v⟫ = ⟪u, v⟫ := by
  rw [polarComplexStructure_apply, polarComplexStructure_apply]
  exact (h.symplecticFormAt x).inner_polarComplexStructure_apply_apply u v

/-- **Polar normalization fixes metric structures.** If the metric of `M` is the compatible metric
`σ(·, J ·)` of a smooth almost complex structure `J`, then the polar normalization of `σ` is
`J`. -/
theorem polarComplexStructure_eq_of_inner_eq (h : σ.IsNondegenerate)
    {J : SmoothAlmostComplexStructure I M} (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v)) :
    h.polarComplexStructure = J :=
  SmoothAlmostComplexStructure.ext fun x v ↦ by
    rw [polarComplexStructure_apply,
      (h.symplecticFormAt x).polarComplexStructure_eq_of_apply_eq_inner
        (J := J.almostComplexStructureAt x) fun u w ↦ by
          rw [symplecticFormAt_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
            hJ]]
    exact J.almostComplexStructureAt_apply x v

section Naturality

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {τ : SmoothTwoForm I' N} [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]

/-- **Naturality of polar normalization.** Let `f : M → N` be a map between manifolds of the same
dimension. If its differential at `x` carries the metric and the form `σ` of `M` at `x` to the
metric and the form `τ` of `N` at `f x`, then it intertwines their polar normalizations:
`df_x ∘ J_x = J_(f x) ∘ df_x`. -/
theorem mfderiv_polarComplexStructure_apply (h : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (hE : finrank ℝ E = finrank ℝ E') {f : M → N} {x : M}
    (hg : ∀ u v : TangentSpace I x, ⟪mfderiv I I' f x u, mfderiv I I' f x v⟫ = ⟪u, v⟫)
    (hσ : ∀ u v : TangentSpace I x,
      τ.eval₂ (f x) (mfderiv I I' f x u) (mfderiv I I' f x v) = σ.eval₂ x u v)
    (v : TangentSpace I x) :
    mfderiv I I' f x (h.polarComplexStructure x v) =
      hτ.polarComplexStructure (f x) (mfderiv I I' f x v) := by
  -- The differential is a linear isometry between spaces of equal dimension, hence a linear
  -- isometric equivalence, and it is a linear symplectomorphism.
  let e : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I' (f x) :=
    ((mfderiv I I' f x).toLinearMap.isometryOfInner hg).toLinearIsometryEquiv hE
  have he : SymplecticForm.IsSymplectomorphism (h.symplecticFormAt x)
      (hτ.symplecticFormAt (f x)) e.toLinearEquiv :=
    SymplecticForm.isSymplectomorphism_iff.2 fun u w ↦ by
      rw [symplecticFormAt_apply, symplecticFormAt_apply]
      exact hσ u w
  rw [polarComplexStructure_apply, polarComplexStructure_apply]
  exact (he.polarComplexStructure_apply v).symm

/-- **Naturality of polar normalization under diffeomorphisms.** A diffeomorphism `ψ : M → N`
which pulls `τ` back to `σ` and is an isometry pulls the polar normalization of `τ` back to the
polar normalization of `σ`. In particular, symplectic isometries of `M` preserve the polar
normalization of its form. -/
theorem pullback_polarComplexStructure (h : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (ψ : M ≃ₘ⟮I, I'⟯ N) (hψ : SmoothForm.mpullback ψ ψ.contMDiff τ = σ)
    (hg : ∀ (x : M) (u v : TangentSpace I x), ⟪mfderiv I I' ψ x u, mfderiv I I' ψ x v⟫ = ⟪u, v⟫) :
    hτ.polarComplexStructure.pullback ψ = h.polarComplexStructure :=
  ((SmoothAlmostComplexStructure.eq_pullback_iff ψ _).2 fun x v ↦
    h.mfderiv_polarComplexStructure_apply hτ
      (ψ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq (hg x)
      (fun u w ↦ by rw [← SmoothForm.eval₂_mpullback ψ ψ.contMDiff τ, hψ]) v).symm

end Naturality

end Metric

/-- **Existence of compatible almost complex structures.** On a Hausdorff σ-compact manifold
modelled on a finite-dimensional space, every fiberwise nondegenerate smooth two-form, in
particular every symplectic form, admits a compatible smooth almost complex structure: the polar
normalization of the form for any smooth Riemannian metric. -/
theorem exists_compatible [T2Space M] [SigmaCompactSpace M] (h : σ.IsNondegenerate) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact ⟨h.polarComplexStructure, h.compatible_polarComplexStructure⟩

omit [FiniteDimensional ℝ E] in
/-- Changing the regularity of a smooth almost complex structure compatible with `σ` keeps it
compatible with `σ` at every point. -/
theorem compatible_toContMDiff (h : σ.IsNondegenerate) {J : SmoothAlmostComplexStructure I M}
    (hJ : σ.Compatible J) (n : ℕ∞) (x : M) :
    (h.symplecticFormAt x).Compatible ((J.toContMDiff n).almostComplexStructureAt x) := by
  rw [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt]
  exact h.compatible_iff.mp hJ x

/-- **Existence of compatible almost complex structures of finite regularity.** On a Hausdorff
σ-compact manifold modelled on a finite-dimensional space, every fiberwise nondegenerate smooth
two-form admits, for every regularity `n`, a `Cⁿ` almost complex structure compatible with it at
every point. -/
theorem exists_compatible_contMDiff [T2Space M] [SigmaCompactSpace M] {n : ℕ∞}
    (h : σ.IsNondegenerate) : ∃ J : ContMDiffAlmostComplexStructure I n M,
      ∀ x, (h.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) := by
  obtain ⟨J, hJ⟩ := h.exists_compatible
  exact ⟨J.toContMDiff n, h.compatible_toContMDiff hJ n⟩

/-- **Existence of invariant compatible almost complex structures for finite groups.** If a finite
group acts smoothly on a Hausdorff σ-compact manifold by maps preserving a fiberwise nondegenerate
smooth two-form `σ`, then `σ` admits a compatible smooth almost complex structure `J` for which
every action map is complex linear: `d(a •)_x ∘ J_x = J_(a • x) ∘ d(a •)_x`. It is the polar
normalization of `σ` for the average of the pullbacks of a smooth Riemannian metric. -/
theorem exists_compatible_mfderiv_smul_apply [T2Space M] [SigmaCompactSpace M] {G : Type*}
    [Group G] [Finite G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] (h : σ.IsNondegenerate)
    (hσ : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      σ.eval₂ (a • x) (mfderiv I I (a • ·) x u) (mfderiv I I (a • ·) x v) = σ.eval₂ x u v) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      ∀ (a : G) (x : M) (v : TangentSpace I x),
        mfderiv I I (a • ·) x (J x v) = J (a • x) (mfderiv I I (a • ·) x v) := by
  have := Fintype.ofFinite G
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(averageRiemannianMetric G g).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle (averageRiemannianMetric G g)
  exact ⟨h.polarComplexStructure, h.compatible_polarComplexStructure, fun a x v ↦
    h.mfderiv_polarComplexStructure_apply h rfl (averageRiemannianMetric_inner_mfderiv G g a x)
      (hσ a x) v⟩

/-- **Existence of invariant compatible almost complex structures for compact groups.** If a
compact Hausdorff topological group, which is also a smooth manifold, acts smoothly on a
Hausdorff σ-compact manifold by maps preserving a fiberwise nondegenerate smooth
two-form `σ`, then `σ` admits a compatible smooth almost complex structure `J` for which every
action map is complex linear: `d(a •)_x ∘ J_x = J_(a • x) ∘ d(a •)_x`. It is the polar
normalization of `σ` for the Haar average of the pullbacks of a smooth Riemannian metric. -/
theorem exists_compatible_mfderiv_smul_apply_of_compactSpace [T2Space M] [SigmaCompactSpace M]
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ChartedSpace HG G] [IsManifold IG ∞ G]
    [MulAction G M] [ContMDiffSMul IG I ∞ G M] (h : σ.IsNondegenerate)
    (hσ : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      σ.eval₂ (a • x) (mfderiv I I (a • ·) x u) (mfderiv I I (a • ·) x v) = σ.eval₂ x u v) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      ∀ (a : G) (x : M) (v : TangentSpace I x),
        mfderiv I I (a • ·) x (J x v) = J (a • x) (mfderiv I I (a • ·) x v) :=
  of_forall_riemannianBundle_inner_mfderiv IG G fun hg' ↦
    ⟨h.polarComplexStructure, h.compatible_polarComplexStructure, fun a x v ↦
      h.mfderiv_polarComplexStructure_apply h rfl (hg' a x) (hσ a x) v⟩

end SmoothTwoForm.IsNondegenerate

end TauCeti
