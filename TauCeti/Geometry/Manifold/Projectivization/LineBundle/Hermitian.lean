/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
import TauCeti.Topology.FiberBundle.Prod

/-!
# Compatible Hermitian structures on projective twists

Hermitian averaging gives each native projective twist, and each native diagonal sum of finitely
many twists, a continuous real metric invariant under multiplication by `i`. Open the scoped
namespace `Projectivization.TwistHermitian` to use the induced fibre norms and complex inner
products.

For three ordered twists, reading the three marked coordinates identifies the diagonal bundle
with the ordered iterated Hermitian sum of the three twist lines. This identification is
continuous in both directions on total spaces and intertwines the native affine coordinate
changes.

## Main declarations

* `Projectivization.twistHermitianMetric`, `Projectivization.twistSumHermitianMetric`: the
  chosen invariant metrics.
* `Projectivization.continuousFiberNorm_twistCore`,
  `Projectivization.continuousFiberNorm_twistSumCore`: their fibre norms are continuous.
* `Projectivization.twistSumHermitianEquiv`: the ordered identification of a three-twist sum
  with the iterated Hermitian sum.
* `Projectivization.twistSumHermitianEquiv_coordChange_mk`: the affine transitions in
  homogeneous coordinates.

## References

* J.-P. Demailly, Complex Analytic and Differential Geometry, author's 2012-06-21 edition,
  Chapter V, Section 15.A, Definition (15.2), pages 277–278.
-/

public noncomputable section

open Bundle TauCeti
open scoped Bundle Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {n : ℕ} {κ : Type*} [Fintype κ]

open scoped TauCeti.ComplexManifold

/-! ### Compatible continuous Hermitian structures -/

local instance twistCore_realVectorBundle (k : ℤ) :
    VectorBundle ℝ ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber

local instance twistSumCore_realVectorBundle (k : κ → ℤ) :
    VectorBundle ℝ (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber

/-- A chosen compatible real metric invariant under the native multiplication by `i` on a
projective twist. Hermitian averaging supplies it for every weight. -/
def twistHermitianMetric (k : ℤ) :
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) 0 ℂ
        (twistCore (𝕜 := ℂ) (n := n) k).Fiber //
      ∀ x (v w : (twistCore (𝕜 := ℂ) (n := n) k).Fiber x),
        g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w} := by
  let h := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, Fin n → ℂ)) (n := 0) (F := ℂ)
    (V := (twistCore (𝕜 := ℂ) (n := n) k).Fiber)
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

namespace TwistHermitian

/-- The fibre norm induced by the chosen invariant metric, with the native fibre topology. -/
@[expose, instance_reducible]
def twistCoreNorm (k : ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    NormedAddCommGroup ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) := by
  letI : RiemannianBundle (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistHermitianMetric k).val.toRiemannianMetric⟩
  exact instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := (twistCore (𝕜 := ℂ) (n := n) k).Fiber) x

attribute [scoped instance] twistCoreNorm

/-- The compatible native complex inner product, obtained by Hermitian averaging. -/
@[expose, instance_reducible]
def twistCoreInnerProduct (k : ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    letI := twistCoreNorm k x
    InnerProductSpace ℂ ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) :=
  (twistHermitianMetric k).val.complexInnerProductSpace (twistHermitianMetric k).property x

attribute [scoped instance] twistCoreInnerProduct

end TwistHermitian

open scoped TwistHermitian

/-- The chosen metric supplies a continuous fibre norm on the actual native twist. -/
instance continuousFiberNorm_twistCore (k : ℤ) :
    ContinuousFiberNorm ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber := by
  let : RiemannianBundle (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistHermitianMetric k).val.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
    instIsContinuousRiemannianBundle
      (twistHermitianMetric (n := n) k).val.toContinuousRiemannianMetric
  infer_instance

/-- A compatible invariant metric on the actual diagonal bundle of finitely many twists. -/
def twistSumHermitianMetric (k : κ → ℤ) :
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) 0 (κ → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber //
      ∀ x (v w : (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x),
        g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w} := by
  let h := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, Fin n → ℂ)) (n := 0) (F := κ → ℂ)
    (V := (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber)
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

namespace TwistHermitian

/-- The compatible fibre norm on the native diagonal bundle of finitely many twists. -/
@[expose, instance_reducible]
def twistSumCoreNorm (k : κ → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    NormedAddCommGroup ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) := by
  letI : RiemannianBundle (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistSumHermitianMetric k).val.toRiemannianMetric⟩
  exact instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber) x

attribute [scoped instance] twistSumCoreNorm

/-- The compatible complex inner product on the native diagonal bundle of finitely many
twists. -/
@[expose, instance_reducible]
def twistSumCoreInnerProduct (k : κ → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    letI := twistSumCoreNorm k x
    InnerProductSpace ℂ ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) :=
  (twistSumHermitianMetric k).val.complexInnerProductSpace (twistSumHermitianMetric k).property x

attribute [scoped instance] twistSumCoreInnerProduct

end TwistHermitian

/-- The chosen metric on a finite twist sum has a continuous native fibre norm. -/
instance continuousFiberNorm_twistSumCore (k : κ → ℤ) :
    ContinuousFiberNorm (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber := by
  let : RiemannianBundle (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistSumHermitianMetric k).val.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
    instIsContinuousRiemannianBundle
      (twistSumHermitianMetric (n := n) k).val.toContinuousRiemannianMetric
  infer_instance

/-- The ordered orthogonal sum of the three actual native twists. -/
abbrev twistHermitianTriple (k : Fin 3 → ℤ) : ℙ ℂ (Fin (n + 1) → ℂ) → Type :=
  HermitianSum ℂ (twistCore (k 0)).Fiber
    (HermitianSum ℂ (twistCore (k 1)).Fiber (twistCore (k 2)).Fiber)

/-- Reading the three marked coordinates identifies the native diagonal bundle fibre with the
ordered iterated Hermitian sum fibre, complex-linearly and continuously. -/
def twistSumHermitianEquiv (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x ≃L[ℂ] twistHermitianTriple k x :=
  (Fin.consEquivL ℂ (fun _ : Fin 3 ↦ ℂ)).symm.trans
    ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr (ContinuousLinearEquiv.finTwoArrow ℂ ℂ))

/-- The ordered identification reads the native marked coordinate projections. -/
@[simp]
theorem twistSumHermitianEquiv_apply (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) :
    twistSumHermitianEquiv k x v = (v 0, (v 1, v 2)) := (rfl)

/-- The inverse ordered identification has first marked coordinate the first summand. -/
@[simp]
theorem twistSumHermitianEquiv_symm_apply_zero (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : twistHermitianTriple k x) : (twistSumHermitianEquiv k x).symm v 0 = v.1 := (rfl)

/-- The inverse ordered identification has second marked coordinate the second summand. -/
@[simp]
theorem twistSumHermitianEquiv_symm_apply_one (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : twistHermitianTriple k x) : (twistSumHermitianEquiv k x).symm v 1 = v.2.1 := (rfl)

/-- The inverse ordered identification has third marked coordinate the third summand. -/
@[simp]
theorem twistSumHermitianEquiv_symm_apply_two (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : twistHermitianTriple k x) : (twistSumHermitianEquiv k x).symm v 2 = v.2.2 := (rfl)

/-- The inverse is the sum of the three native coordinate insertions. -/
theorem twistSumHermitianEquiv_symm_apply (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : twistHermitianTriple k x) :
    (twistSumHermitianEquiv k x).symm v =
      (Pi.single 0 v.1 : Fin 3 → ℂ) + (Pi.single 1 v.2.1 : Fin 3 → ℂ) +
        (Pi.single 2 v.2.2 : Fin 3 → ℂ) := by
  rw [← Finset.univ_sum_single ((twistSumHermitianEquiv k x).symm v : Fin 3 → ℂ),
    Fin.sum_univ_three, twistSumHermitianEquiv_symm_apply_zero,
    twistSumHermitianEquiv_symm_apply_one, twistSumHermitianEquiv_symm_apply_two]

/-- The fibrewise ordered identification is continuous on total spaces, by the three native
coordinate-projection maps. It lies over the identity of projective space. -/
theorem continuous_twistSumHermitianEquiv (k : Fin 3 → ℤ) :
    Continuous fun p : TotalSpace (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber ↦
      TotalSpace.mk' (ℂ × (ℂ × ℂ)) p.proj (twistSumHermitianEquiv k p.proj p.snd) := by
  simp only [twistSumHermitianEquiv_apply]
  apply FiberBundle.Prod.continuous_iff.mpr
  refine ⟨(contMDiff_twistSumCore_apply k 0 (r := 0)).continuous, ?_⟩
  exact FiberBundle.Prod.continuous_iff.mpr
    ⟨(contMDiff_twistSumCore_apply k 1 (r := 0)).continuous,
      (contMDiff_twistSumCore_apply k 2 (r := 0)).continuous⟩

/-- The inverse, assembled from the marked coordinate insertions, is continuous on total spaces. -/
theorem continuous_twistSumHermitianEquiv_symm (k : Fin 3 → ℤ) :
    Continuous fun p : TotalSpace (ℂ × (ℂ × ℂ)) (twistHermitianTriple (n := n) k) ↦
      TotalSpace.mk' (Fin 3 → ℂ) p.proj ((twistSumHermitianEquiv k p.proj).symm p.snd) :=
  continuous_bundle_symm (twistSumHermitianEquiv k) (continuous_twistSumHermitianEquiv k)

/-! ### Marked affine transitions -/

/-- The ordered fibre identification intertwines the native affine coordinate changes with
those of the three marked twist lines. -/
theorem twistSumHermitianEquiv_coordChange (k : Fin 3 → ℤ) (i j : Fin (n + 1))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) (v : Fin 3 → ℂ) :
    twistSumHermitianEquiv k x ((twistSumCore k).coordChange i j x v) =
      ((twistCore (k 0)).coordChange i j x (v 0),
        ((twistCore (k 1)).coordChange i j x (v 1),
          (twistCore (k 2)).coordChange i j x (v 2))) := by
  refine (twistSumHermitianEquiv_apply k x ((twistSumCore k).coordChange i j x v)).trans ?_
  simp only [twistSumCore_coordChange_apply, twistCore_coordChange_apply]
  -- Both sides now agree except that the left coordinates are typed in the bundle fibre.
  rfl

/-- In homogeneous coordinates the three affine transitions are the corresponding integral
powers, including negative weights. Nonzero chart coordinates are precisely the usual overlap
condition; the formula also retains the native convention outside that overlap. -/
theorem twistSumHermitianEquiv_coordChange_mk (k : Fin 3 → ℤ) (i j : Fin (n + 1))
    (z : Fin (n + 1) → ℂ) (hz : z ≠ 0) (v : Fin 3 → ℂ) :
    twistSumHermitianEquiv k (mk ℂ z hz) ((twistSumCore k).coordChange i j (mk ℂ z hz) v) =
      ((z i / z j) ^ (k 0) * v 0,
        ((z i / z j) ^ (k 1) * v 1, (z i / z j) ^ (k 2) * v 2)) := by
  rw [twistSumHermitianEquiv_coordChange]
  simp only [twistCore_coordChange_apply, twistTransition_mk]
  rfl

end Projectivization
