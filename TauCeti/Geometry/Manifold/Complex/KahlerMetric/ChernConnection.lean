/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.HolomorphicTangentBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pullback.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection

/-!
# The Chern connection of a Kähler manifold is its Levi-Civita connection

Let `g` be a Hermitian metric on a complex manifold `M` with almost complex structure `J`. The
holomorphic tangent bundle of `M` with the metric `g` is a Hermitian holomorphic vector bundle, so
it has a Chern connection. Read on the tangent bundle of the underlying real manifold, this is
`Bundle.ContMDiffRiemannianMetric.chernConnection`: the unique connection which preserves `g` and
`J` and has `(0,1)`-part `∂bar`. The Levi-Civita connection is the unique connection which
preserves `g` and is torsion-free. The two are the same exactly for Kähler metrics.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.chernConnection`: the Chern connection of a Hermitian metric on
  a complex manifold, as a connection on the real tangent bundle.
* `Bundle.ContMDiffRiemannianMetric.holomorphicTangentMetric`: the same metric on the holomorphic
  tangent bundle.

## Main results

* `Bundle.ContMDiffRiemannianMetric.holomorphicTangentEquiv_symm_chernConnection`: on the
  holomorphic tangent bundle it is the Chern connection `TauCeti.chernConnection`.
* `Bundle.ContMDiffRiemannianMetric.contMDiffCovariantDerivative_chernConnection`: it is smooth for
  a smooth metric.
* `Bundle.ContMDiffRiemannianMetric.apply_eq_chernConnection`: uniqueness of the Chern connection.
* `Bundle.ContMDiffRiemannianMetric.apply_eq_chernConnection_of_isTorsionFree`: a torsion-free
  connection preserving `g` and `J` is the Chern connection.
* `TauCeti.isKahlerMetric_iff_hom_leviCivitaConnection_eq_zero`: a Hermitian metric is Kähler
  exactly when `∇J = 0` for its Levi-Civita connection.
* `TauCeti.IsKahlerMetric.chernConnection_apply_eq_leviCivitaConnection`: **the Chern connection of
  a Kähler metric is its Levi-Civita connection**.
* `TauCeti.isKahlerMetric_iff_isTorsionFree_chernConnection` and
  `TauCeti.isKahlerMetric_iff_chernConnection_apply_eq_leviCivitaConnection`: conversely, a
  Hermitian metric is Kähler if its Chern connection is torsion-free, or agrees with its
  Levi-Civita connection.

## Implementation notes

Covariant derivatives take junk values on sections which are not differentiable at a point, so the
two connections are compared on vector fields at the points where they are differentiable.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

noncomputable section

open Bundle CovariantDerivative TangentSpace TauCeti
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace Bundle.ContMDiffRiemannianMetric

section Chern

variable {n : ℕ∞ω}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

/-- The metric on the holomorphic tangent bundle given by a metric on the real tangent bundle: its
pullback along `TangentSpace.complexToRealEquiv`. -/
def holomorphicTangentMetric
    [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
  g.pullbackBundleEquiv (fun x ↦ complexToRealEquiv x) contMDiff_complexToRealEquiv

omit [FiniteDimensional ℂ E] in
/-- The metric on the holomorphic tangent bundle is the given metric on the real tangent vectors. -/
@[simp]
theorem holomorphicTangentMetric_inner
    [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] (x : M)
    (v w : TangentSpace 𝓘(ℂ, E) x) :
    g.holomorphicTangentMetric.inner x v w =
      g.inner x (complexToRealEquiv x v) (complexToRealEquiv x w) :=
  g.pullbackBundleEquiv_inner _ _ x v w

include hg in
omit [FiniteDimensional ℂ E] in
/-- If multiplication by `i` preserves `g`, then it preserves the metric given by `g` on the
holomorphic tangent bundle. -/
theorem holomorphicTangentMetric_inner_I_smul
    [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] (x : M)
    (v w : TangentSpace 𝓘(ℂ, E) x) :
    g.holomorphicTangentMetric.inner x (Complex.I • v) (Complex.I • w) =
      g.holomorphicTangentMetric.inner x v w := by
  rw [holomorphicTangentMetric_inner, holomorphicTangentMetric_inner, complexToRealEquiv_I_smul,
    complexToRealEquiv_I_smul, g.inner_ofComplexManifold_apply hg]

/-- **The Chern connection of a Hermitian metric on a complex manifold**, as a connection on the
tangent bundle of the underlying real manifold. It is the connection which corresponds under
`CovariantDerivative.holomorphicTangentEquiv` to the Chern connection `TauCeti.chernConnection` of
the holomorphic tangent bundle with the metric `g`
(`Bundle.ContMDiffRiemannianMetric.holomorphicTangentEquiv_symm_chernConnection`), and is
characterized by `Bundle.ContMDiffRiemannianMetric.apply_eq_chernConnection`. -/
def chernConnection (hn : 1 ≤ n := by simp) :
    _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  haveI : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  letI : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  holomorphicTangentEquiv E M (TauCeti.chernConnection E E (TangentSpace 𝓘(ℂ, E) : M → Type _)
    (g.holomorphicTangentMetric_inner_I_smul hg))

variable (hn : 1 ≤ n)

/-- Read on the holomorphic tangent bundle, `g.chernConnection` is the Chern connection
`TauCeti.chernConnection` of that holomorphic bundle with the metric `g`. -/
theorem holomorphicTangentEquiv_symm_chernConnection
    [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] :
    letI : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
      ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hn
    (holomorphicTangentEquiv E M).symm (g.chernConnection hg hn) =
      TauCeti.chernConnection E E (TangentSpace 𝓘(ℂ, E) : M → Type _)
        (g.holomorphicTangentMetric_inner_I_smul hg) := by
  rw [chernConnection, Equiv.symm_apply_apply]

/-- Transport of connections between the holomorphic and the real tangent bundle preserves and
reflects compatibility with the metric. -/
private theorem isMetricCompatible_holomorphicTangentEquiv_iff
    [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)]
    {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℂ, E) : M → Type _)} :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hn
    letI : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
      ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hn
    (holomorphicTangentEquiv E M cov).IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E)) ↔
      cov.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℂ, E)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  rw [holomorphicTangentEquiv_def]
  exact isMetricCompatible_congr_iff _ _
    fun x a b ↦ (g.holomorphicTangentMetric_inner x a b).symm

/-- The Chern connection preserves the metric. -/
theorem isMetricCompatible_chernConnection :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hn
    (g.chernConnection hg hn).IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E)) := by
  have : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  rw [chernConnection]
  exact (g.isMetricCompatible_holomorphicTangentEquiv_iff hn).2
    (isChernConnection_chernConnection (V := (TangentSpace 𝓘(ℂ, E) : M → Type _))
      (g.holomorphicTangentMetric_inner_I_smul hg)).isMetricCompatible

/-- The almost complex structure is parallel for the Chern connection. -/
@[simp]
theorem hom_chernConnection_ofComplexManifold (x : M) :
    (g.chernConnection hg hn).hom (g.chernConnection hg hn)
      (ofComplexManifold E M).toEndomorphism x = 0 := by
  have : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  rw [hom_ofComplexManifold_eq_zero_iff, chernConnection, Equiv.symm_apply_apply]
  exact fun σ hσ ↦ (isChernConnection_chernConnection (V := (TangentSpace 𝓘(ℂ, E) : M → Type _))
    (g.holomorphicTangentMetric_inner_I_smul hg)).apply_I_smul hσ

variable [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)]

/-- The `(0,1)`-part of the Chern connection, read on the holomorphic tangent bundle, is the
Cauchy–Riemann operator `∂bar`. -/
theorem zeroOnePart_chernConnection {σ : Π x : M, TangentSpace 𝓘(ℂ, E) x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    (ofComplexManifold E M).zeroOnePart
      ((holomorphicTangentEquiv E M).symm (g.chernConnection hg hn) σ x) = dbarSection E E σ x := by
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  rw [chernConnection, Equiv.symm_apply_apply]
  exact (isChernConnection_chernConnection (V := (TangentSpace 𝓘(ℂ, E) : M → Type _))
    (g.holomorphicTangentMetric_inner_I_smul hg)).zeroOnePart_apply hσ

variable {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)}
  {σ : Π x : M, TangentSpace 𝓘(ℝ, E) x} {x : M}

/-- **Uniqueness of the Chern connection.** A connection which preserves the metric and the almost
complex structure, and whose `(0,1)`-part on the holomorphic tangent bundle is `∂bar`, agrees with
the Chern connection on every vector field at the points where it is differentiable. The conditions
on the almost complex structure and on the `(0,1)`-part are only needed at that point. -/
theorem apply_eq_chernConnection
    (hm : letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le hn
      cov.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E)))
    (hJ : cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0)
    (hD : ∀ ⦃τ : Π x : M, TangentSpace 𝓘(ℂ, E) x⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% τ) x →
        (ofComplexManifold E M).zeroOnePart ((holomorphicTangentEquiv E M).symm cov τ x) =
          dbarSection E E τ x)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    cov σ x = g.chernConnection hg hn σ x := by
  have hσ' := mdifferentiableAt_complexToRealEquiv_symm_apply hσ
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hm' : ((holomorphicTangentEquiv E M).symm cov).IsMetricCompatible (M := M)
      (V := (TangentSpace 𝓘(ℂ, E) : M → Type _)) :=
    (g.isMetricCompatible_holomorphicTangentEquiv_iff hn).1 (by rwa [Equiv.apply_symm_apply])
  have h := isChernConnection_chernConnection (E := E) (F := E)
    (V := (TangentSpace 𝓘(ℂ, E) : M → Type _))
    (g.holomorphicTangentMetric_inner_I_smul hg)
  have h' := hm'.apply_eq_of_zeroOnePart_eq h.isMetricCompatible
    (hom_ofComplexManifold_eq_zero_iff.1 hJ) (fun _ hτ ↦ h.apply_I_smul hτ)
    (fun _ hτ ↦ (hD hτ).trans (h.zeroOnePart_apply hτ).symm) hσ'
  ext v
  rw [chernConnection, holomorphicTangentEquiv_apply, ← h', holomorphicTangentEquiv_symm_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

end Chern

variable {n : ℕ∞ω}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) (hn : 1 ≤ n)

/-- **A torsion-free connection which preserves the metric and the almost complex structure is the
Chern connection**, on every vector field at the points where it is differentiable. The almost
complex structure only needs to be parallel at that point. -/
theorem apply_eq_chernConnection_of_isTorsionFree
    {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)}
    (ht : cov.IsTorsionFree)
    (hm : letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le hn
      cov.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E)))
    {σ : Π x : M, TangentSpace 𝓘(ℝ, E) x} {x : M}
    (hJ : cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    cov σ x = g.chernConnection hg hn σ x :=
  have : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  g.apply_eq_chernConnection hg hn hm hJ
    (fun _ hτ ↦ ht.zeroOnePart_holomorphicTangentEquiv_symm hJ hτ) hσ

/-- The Chern connection of a smooth Hermitian metric on a complex manifold is smooth. -/
instance contMDiffCovariantDerivative_chernConnection [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hn : (1 : ℕ∞ω) ≤ ∞) :
    (g.chernConnection hg hn).ContMDiffCovariantDerivative ∞ := by
  have : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    VectorBundle.restrictScalars ℝ ℂ E _
  let : RiemannianBundle (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    ⟨g.holomorphicTangentMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℂ, E) : M → Type _) :=
    instIsContMDiffRiemannianBundle g.holomorphicTangentMetric
  have : (TauCeti.chernConnection E E (TangentSpace 𝓘(ℂ, E) : M → Type _)
      (g.holomorphicTangentMetric_inner_I_smul hg)).ContMDiffCovariantDerivative ∞ :=
    TauCeti.contMDiffCovariantDerivative_chernConnection (E := E) (M := M) (F := E)
      (V := (TangentSpace 𝓘(ℂ, E) : M → Type _)) (g.holomorphicTangentMetric_inner_I_smul hg)
  rw [← (holomorphicTangentEquiv E M).apply_symm_apply (g.chernConnection hg hn),
    holomorphicTangentEquiv_symm_chernConnection]
  exact .holomorphicTangentEquiv _

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _)}

/-- Let `∇` be a torsion-free connection which preserves a Hermitian metric on a complex manifold.
The metric is Kähler exactly when the almost complex structure is parallel for `∇`. -/
theorem isKahlerMetric_iff_hom_eq_zero
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)}
    (ht : cov.IsTorsionFree)
    (hm : letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      cov.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E))) :
    IsKahlerMetric g ↔ ∀ x, cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0 := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  have h := (ofComplexManifold E M).hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero hJ ht hm
  rw [and_iff_left SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold,
    ← g.fundamentalForm_eq_kahlerTwoForm hg hJ] at h
  exact ⟨fun hk ↦ h.2 hk.isClosed_fundamentalForm, fun hk ↦ ⟨hg, h.1 hk⟩⟩

/-- **Kähler metrics are those for which the complex structure is parallel.** A Hermitian metric on
a complex manifold is Kähler exactly when the almost complex structure is parallel for its
Levi-Civita connection. -/
theorem isKahlerMetric_iff_hom_leviCivitaConnection_eq_zero
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    IsKahlerMetric g ↔ ∀ x, g.leviCivitaConnection.hom g.leviCivitaConnection
      (ofComplexManifold E M).toEndomorphism x = 0 :=
  isKahlerMetric_iff_hom_eq_zero hg (g.isTorsionFree_leviCivitaConnection (by simp))
    (g.isMetricCompatible_leviCivitaConnection (by simp))

/-- **The Chern connection of a Kähler metric is its Levi-Civita connection**, on every vector field
at the points where it is differentiable. -/
theorem IsKahlerMetric.chernConnection_apply_eq_leviCivitaConnection (hg : IsKahlerMetric g)
    {σ : Π x : M, TangentSpace 𝓘(ℝ, E) x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    (g.chernConnection hg.inner_I_smul) σ x = (g.leviCivitaConnection) σ x :=
  (g.apply_eq_chernConnection_of_isTorsionFree hg.inner_I_smul (by simp)
    (g.isTorsionFree_leviCivitaConnection (by simp))
    (g.isMetricCompatible_leviCivitaConnection (by simp))
    ((isKahlerMetric_iff_hom_leviCivitaConnection_eq_zero hg.inner_I_smul).1 hg x) hσ).symm

/-- A Hermitian metric on a complex manifold is Kähler exactly when its Chern connection is
torsion-free. -/
theorem isKahlerMetric_iff_isTorsionFree_chernConnection
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    IsKahlerMetric g ↔ (g.chernConnection hg).IsTorsionFree := by
  refine ⟨fun hk ↦ (isTorsionFree_iff _).2 fun hX hY ↦ ?_, fun ht ↦ ?_⟩
  · rw [hk.chernConnection_apply_eq_leviCivitaConnection hX,
      hk.chernConnection_apply_eq_leviCivitaConnection hY]
    exact (isTorsionFree_iff _).1 (g.isTorsionFree_leviCivitaConnection (by simp)) hX hY
  · exact (isKahlerMetric_iff_hom_eq_zero hg ht
      (g.isMetricCompatible_chernConnection hg (by simp))).2
        (g.hom_chernConnection_ofComplexManifold hg (by simp))

/-- A Hermitian metric on a complex manifold is Kähler exactly when its Chern connection agrees with
its Levi-Civita connection on every vector field at the points where it is differentiable. -/
theorem isKahlerMetric_iff_chernConnection_apply_eq_leviCivitaConnection
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    IsKahlerMetric g ↔ ∀ ⦃σ : Π x : M, TangentSpace 𝓘(ℝ, E) x⦄ ⦃x : M⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x →
        (g.chernConnection hg) σ x = (g.leviCivitaConnection) σ x := by
  refine ⟨fun hk _ _ hσ ↦ hk.chernConnection_apply_eq_leviCivitaConnection hσ, fun h ↦ ?_⟩
  refine (isKahlerMetric_iff_isTorsionFree_chernConnection hg).2
    ((isTorsionFree_iff _).2 fun hX hY ↦ ?_)
  rw [h hX, h hY]
  exact (isTorsionFree_iff _).1 (g.isTorsionFree_leviCivitaConnection (by simp)) hX hY

end TauCeti
