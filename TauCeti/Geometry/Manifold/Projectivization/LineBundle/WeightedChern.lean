/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tensor
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.HyperplaneClass
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.WhitneySum
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
import all TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
import all TauCeti.LinearAlgebra.Projectivization.EnriquesCover
import all TauCeti.Geometry.Manifold.Projectivization.LineBundle
import all TauCeti.Topology.VectorBundle.Riemannian.DirectSum
import all Mathlib.Topology.VectorBundle.Basic
import all Mathlib.Topology.FiberBundle.Basic
import all Mathlib.Topology.VectorBundle.Riemannian
import all TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integral Chern classes of ordered projective twist sums

The native tensor comparison computes the first Chern class of every integral twist, with the
positive hyperplane class defined by the native hyperplane bundle. The three ordered summands
retain their native coordinate projections, insertions and affine transitions.

Open the scoped namespace `Projectivization.WeightedChern` to use the compatible fibre norms
and complex inner products supplied by the native invariant-metric construction.

## References

* J.-P. Demailly, Complex Analytic and Differential Geometry, author's 2012-06-21 edition,
  Chapter V, Section 15.A, Definition (15.2), pages 277–278.
* J. Milnor and J. Stasheff, Characteristic Classes, Princeton, 1974, Section 14,
  formula (14.7) and Lemma 14.9.
* I. Dolgachev, A Brief Introduction to Enriques Surfaces, arXiv:1412.7744v2, Section 4, page 12.
-/

public noncomputable section

open Bundle TauCeti Module CategoryTheory MonoidalCategory DirectSum
open scoped Bundle Manifold ContDiff LinearAlgebra.Projectivization TensorProduct
  TauCeti.ModuleTopology

namespace Projectivization

variable {n : ℕ}

/-- The native tensor comparison makes the integral first Chern class additive in the twist. -/
theorem firstChernClass_twistCore_add (a b : ℤ) :
    firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) (a + b)).Fiber =
      firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) a).Fiber +
        firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) b).Fiber := by
  have hc : Continuous fun p : TotalSpace (ProjectiveTensor ℂ ℂ ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ (twistCore a).Fiber x ⊗[ℂ] (twistCore b).Fiber x) ↦
        TotalSpace.mk' ℂ p.proj (twistTensorEquiv a b p.proj p.snd) := by
    exact (twistTensorDiffeomorph (𝕜 := ℂ) (n := n) a b).continuous.congr fun p ↦
      twistTensorDiffeomorph_apply a b p
  have he := firstChernClass_eq_of_fiberwise
    (F := ℂ) (E := (twistCore (𝕜 := ℂ) (n := n) (a + b)).Fiber)
    (F' := ProjectiveTensor ℂ ℂ ℂ)
    (E' := fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ (twistCore a).Fiber x ⊗[ℂ] (twistCore b).Fiber x)
    (φ := fun x ↦ twistTensorEquiv a b x) hc
  exact he.symm.trans (firstChernClass_tensorProduct_eq_add
    (F₁ := ℂ) (F₂ := ℂ) (E₁ := (twistCore a).Fiber) (E₂ := (twistCore b).Fiber)
    (finrank_self ℂ) (finrank_self ℂ))

/-- The first Chern class of the native zero twist vanishes. -/
@[simp]
theorem firstChernClass_twistCore_zero :
    firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) 0).Fiber = 0 := by
  have h := firstChernClass_twistCore_add (n := n) 0 0
  apply add_left_cancel (a := firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) 0).Fiber)
  simpa only [Int.reduceAdd, zero_add, add_zero] using h.symm

/-- Every integral twist has first Chern class its weight times the marked positive hyperplane
class, including zero and all negative twists. -/
theorem firstChernClass_twistCore (k : ℤ) :
    firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber = k • hyperplaneClass n := by
  have hnat (m : ℕ) : firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) (m : ℤ)).Fiber =
      (m : ℤ) • hyperplaneClass n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, firstChernClass_twistCore_add, ih]
      simp only [add_zsmul, one_zsmul, ← hyperplaneClass_def]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    have hz : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
    have h := firstChernClass_twistCore_add (n := n) ((m + 1 : ℕ) : ℤ) (Int.negSucc m)
    rw [hz, firstChernClass_twistCore_zero, hnat] at h
    have hc : firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) (Int.negSucc m)).Fiber =
        -(((m + 1 : ℕ) : ℤ) • hyperplaneClass n) := by
      apply eq_neg_iff_add_eq_zero.mpr
      simpa only [add_comm] using h.symm
    simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_zsmul] using hc

/-! ### Compatible continuous Hermitian structures -/

open scoped TauCeti.ComplexManifold

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
  VectorBundleCore.vectorBundleRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

local instance twistCore_realVectorBundle (k : ℤ) :
    VectorBundle ℝ ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber

local instance twistSumCore_realVectorBundle (k : Fin 3 → ℤ) :
    VectorBundle ℝ (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber

/-- A chosen compatible real metric invariant under the native multiplication by `i` on a
projective twist. The landed Hermitian averaging construction supplies it for every weight. -/
def twistHermitianMetric (k : ℤ) :
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) 0 ℂ
        (twistCore (𝕜 := ℂ) (n := n) k).Fiber //
      ∀ x (v w : (twistCore (𝕜 := ℂ) (n := n) k).Fiber x),
        g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w} := by
  let h := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, Fin n → ℂ)) (n := 0) (F := ℂ)
    (V := (twistCore (𝕜 := ℂ) (n := n) k).Fiber)
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

namespace WeightedChern

/-- The fibre norm induced by the chosen invariant metric, with the native fibre topology. -/
@[expose, instance_reducible]
def twistCoreNorm (k : ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    NormedAddCommGroup ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) := by
  letI : RiemannianBundle (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistHermitianMetric k).val.toRiemannianMetric⟩
  exact instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := (twistCore (𝕜 := ℂ) (n := n) k).Fiber) x

/-- The scoped compatible norm on a native projective twist fibre. -/
scoped instance (k : ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    NormedAddCommGroup ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) := twistCoreNorm k x

/-- The compatible native complex inner product, obtained by Hermitian averaging. -/
@[expose, instance_reducible]
def twistCoreInnerProduct (k : ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    letI := twistCoreNorm k x
    InnerProductSpace ℂ ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) :=
  (twistHermitianMetric k).val.complexInnerProductSpace (twistHermitianMetric k).property x

/-- The scoped compatible complex inner product on a native projective twist fibre. -/
scoped instance (k : ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    letI := twistCoreNorm k x
    InnerProductSpace ℂ ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) := twistCoreInnerProduct k x

end WeightedChern

open scoped WeightedChern

/-- The chosen metric supplies a continuous fibre norm on the actual native twist. -/
instance continuousFiberNorm_twistCore (k : ℤ) :
    ContinuousFiberNorm ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber := by
  let : RiemannianBundle (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistHermitianMetric k).val.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℝ ((twistCore (𝕜 := ℂ) (n := n) k).Fiber x) := fun x ↦
    .ofCoreOfTopology ((twistHermitianMetric k).val.toRiemannianMetric.toCore x)
      ((twistHermitianMetric k).val.toRiemannianMetric.continuousAt x)
      ((twistHermitianMetric k).val.toRiemannianMetric.isVonNBounded x)
  let : IsContinuousRiemannianBundle ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber :=
    instIsContinuousRiemannianBundle
      (twistHermitianMetric (n := n) k).val.toContinuousRiemannianMetric
  infer_instance

/-- A compatible invariant metric on the actual diagonal three-twist bundle. -/
def twistSumHermitianMetric (k : Fin 3 → ℤ) :
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) 0 (Fin 3 → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber //
      ∀ x (v w : (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x),
        g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w} := by
  let h := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, Fin n → ℂ)) (n := 0) (F := Fin 3 → ℂ)
    (V := (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber)
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

namespace WeightedChern

/-- The compatible fibre norm on the native diagonal three-twist bundle. -/
@[expose, instance_reducible]
def twistSumCoreNorm (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    NormedAddCommGroup ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) := by
  letI : RiemannianBundle (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistSumHermitianMetric k).val.toRiemannianMetric⟩
  exact instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber) x

/-- The scoped compatible norm on a native ordered three-twist fibre. -/
scoped instance (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    NormedAddCommGroup ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) := twistSumCoreNorm k x

/-- The compatible complex inner product on the native diagonal three-twist bundle. -/
@[expose, instance_reducible]
def twistSumCoreInnerProduct (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    letI := twistSumCoreNorm k x
    InnerProductSpace ℂ ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) :=
  (twistSumHermitianMetric k).val.complexInnerProductSpace (twistSumHermitianMetric k).property x

/-- The scoped compatible complex inner product on a native ordered three-twist fibre. -/
scoped instance (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    letI := twistSumCoreNorm k x
    InnerProductSpace ℂ ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) :=
  twistSumCoreInnerProduct k x

end WeightedChern

/-- The chosen three-twist metric has a continuous native fibre norm. -/
instance continuousFiberNorm_twistSumCore (k : Fin 3 → ℤ) :
    ContinuousFiberNorm (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber := by
  let : RiemannianBundle (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
    ⟨(twistSumHermitianMetric k).val.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℝ ((twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) := fun x ↦
    .ofCoreOfTopology ((twistSumHermitianMetric (n := n) k).val.toRiemannianMetric.toCore x)
      ((twistSumHermitianMetric (n := n) k).val.toRiemannianMetric.continuousAt x)
      ((twistSumHermitianMetric (n := n) k).val.toRiemannianMetric.isVonNBounded x)
  let : IsContinuousRiemannianBundle (Fin 3 → ℂ)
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
@[expose]
def twistSumHermitianEquiv (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x ≃L[ℂ] twistHermitianTriple k x where
  toFun v := (v 0, (v 1, v 2))
  invFun v := ![v.1, v.2.1, v.2.2]
  left_inv v := by
    change (fun i : Fin 3 ↦ ![v 0, v 1, v 2] i) = v
    funext i
    fin_cases i <;> rfl
  right_inv v := by rcases v with ⟨v, w, z⟩; rfl
  map_add' v w := rfl
  map_smul' c v := rfl
  continuous_toFun := by
    change Continuous (fun v : Fin 3 → ℂ ↦ (v 0, (v 1, v 2)))
    exact (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  continuous_invFun := by
    change Continuous (fun v : ℂ × (ℂ × ℂ) ↦ ![v.1, v.2.1, v.2.2])
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

/-- The ordered identification reads the native marked coordinate projections. -/
@[simp]
theorem twistSumHermitianEquiv_apply (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber x) :
    twistSumHermitianEquiv k x v = (v 0, (v 1, v 2)) := rfl

/-- The inverse is the sum of the three native coordinate insertions. -/
theorem twistSumHermitianEquiv_symm_apply (k : Fin 3 → ℤ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : twistHermitianTriple k x) :
    (twistSumHermitianEquiv k x).symm v =
      (Pi.single 0 v.1 : Fin 3 → ℂ) + (Pi.single 1 v.2.1 : Fin 3 → ℂ) +
        (Pi.single 2 v.2.2 : Fin 3 → ℂ) := by
  have h (a b c : ℂ) : ![a, b, c] =
      (Pi.single 0 a : Fin 3 → ℂ) + (Pi.single 1 b : Fin 3 → ℂ) +
        (Pi.single 2 c : Fin 3 → ℂ) := by
    funext i
    fin_cases i <;> simp [Pi.single]
  exact h v.1 v.2.1 v.2.2

/-- The fibrewise ordered identification is continuous on total spaces, by the three landed
native coordinate-projection maps. It lies over the identity of projective space. -/
theorem continuous_twistSumHermitianEquiv (k : Fin 3 → ℤ) :
    Continuous fun p : TotalSpace (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber ↦
      TotalSpace.mk' (ℂ × (ℂ × ℂ)) p.proj (twistSumHermitianEquiv k p.proj p.snd) := by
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
  change (((twistSumCore k).coordChange i j x v) 0,
    (((twistSumCore k).coordChange i j x v) 1,
      ((twistSumCore k).coordChange i j x v) 2)) = _
  simp only [twistSumCore_coordChange_apply, twistCore_coordChange_apply]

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

/-! ### The ordered total Chern class -/

attribute [local instance 1100] ModuleCat.instLinear

/-- The integral cohomology group of degree `2 i` of native projective space, with unit
coefficients as in the projective-relation Chern classes. -/
abbrev projectiveEvenCohomologyGrade (n i : ℕ) :=
  ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).singularCohomology
    (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i) : Type)

/-- The degree-graded even integral cohomology ring of native projective space. -/
abbrev projectiveEvenCohomology (n : ℕ) := ⨁ i : ℕ, projectiveEvenCohomologyGrade n i

/-- The marked positive hyperplane class in the even integral cohomology ring, with the native
coefficient equivalence applied before the degree-one inclusion. -/
def evenHyperplaneClass (n : ℕ) : projectiveEvenCohomology n :=
  of (projectiveEvenCohomologyGrade n) 1
    ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyEquiv 2 (hyperplaneClass n))

local instance : Fact (finrank ℂ ℂ = finrank ℂ ℂ) := ⟨rfl⟩
local instance : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 2)) = finrank ℂ (ℂ × ℂ)) :=
  ⟨by simp⟩
local instance : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = finrank ℂ (ℂ × (ℂ × ℂ))) :=
  ⟨by simp⟩
local instance : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = finrank ℂ (Fin 3 → ℂ)) :=
  ⟨by simp⟩

/-- The degree-one native Chern coefficient of a twist is its integral weight times the
positive hyperplane class, after the native coefficient equivalence. -/
theorem of_chernClass_twistCore_one (k : ℤ) :
    of (projectiveEvenCohomologyGrade n) 1
      (chernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber ℂ 1) =
        k • evenHyperplaneClass n := by
  rw [chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    firstChernClass_twistCore, map_zsmul, map_zsmul]
  rfl

/-- The total Chern class of every integral native twist line. -/
theorem totalChernClass_twistCore (k : ℤ) :
    totalChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber ℂ =
      1 + k • evenHyperplaneClass n := by
  rw [totalChernClass_eq_one_add_of_finrank_eq_one (finrank_self ℂ),
    of_chernClass_twistCore_one k]

/-- Whitney's formula on the actual native diagonal bundle gives the ordered three-factor
product; the total-space comparison is over the identity, with no unmerged normal-bundle input. -/
theorem totalChernClass_twistSumCore (k : Fin 3 → ℤ) :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
        (EuclideanSpace ℂ (Fin 3)) = ∏ i : Fin 3, (1 + k i • evenHyperplaneClass n) := by
  rw [totalChernClass_eq_of_continuousLinearEquiv
    (V := EuclideanSpace ℂ (Fin 3)) (V' := EuclideanSpace ℂ (Fin 3))
    (continuous_twistSumHermitianEquiv k)]
  rw [totalChernClass_hermitianSum (V₁ := ℂ) (V₂ := EuclideanSpace ℂ (Fin 2)),
    totalChernClass_hermitianSum (V₁ := ℂ) (V₂ := ℂ)]
  simp only [totalChernClass_twistCore, Fin.prod_univ_three]
  ring

/-- The three elementary symmetric coefficients of the native weighted three-twist bundle
in the even integral cohomology ring. -/
theorem totalChernClass_twistSumCore_expanded (k : Fin 3 → ℤ) :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
        (EuclideanSpace ℂ (Fin 3)) =
      1 + (k 0 + k 1 + k 2) • evenHyperplaneClass n +
        (k 0 * k 1 + k 0 * k 2 + k 1 * k 2) • evenHyperplaneClass n ^ 2 +
          (k 0 * k 1 * k 2) • evenHyperplaneClass n ^ 3 := by
  rw [totalChernClass_twistSumCore k, Fin.prod_univ_three]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
  ring

/-- The actual degree-two, degree-four and degree-six Chern classes are the first three
elementary symmetric polynomials times the corresponding cup powers of the marked class.
This extracts the coefficients in their individual integral cohomology groups, including
projective dimensions in which a cup power vanishes. -/
theorem chernClass_twistSumCore_coefficients (k : Fin 3 → ℤ) :
    let h := (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyEquiv 2
      (hyperplaneClass n)
    chernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
        (EuclideanSpace ℂ (Fin 3)) 1 = (k 0 + k 1 + k 2) • h ∧
      chernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
          (EuclideanSpace ℂ (Fin 3)) 2 =
        (k 0 * k 1 + k 0 * k 2 + k 1 * k 2) •
          TopCat.singularCohomologyPow h 2 (by decide) ∧
      chernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
          (EuclideanSpace ℂ (Fin 3)) 3 =
        (k 0 * k 1 * k 2) • TopCat.singularCohomologyPow h 3 (by decide) := by
  dsimp only
  have h := totalChernClass_twistSumCore_expanded (n := n) k
  simp only [evenHyperplaneClass] at h
  rw [← TopCat.of_singularCohomologyPow_evenSingularCohomology _ 2,
    ← TopCat.of_singularCohomologyPow_evenSingularCohomology _ 3] at h
  simp only [← map_zsmul] at h
  refine ⟨?_, ?_, ?_⟩
  · have hi := congrArg (fun a : projectiveEvenCohomology n ↦ a 1) h
    simp only [DirectSum.add_apply, DirectSum.of_apply,
      totalChernClass_apply,
      (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).one_evenSingularCohomology,
      dite_true, dite_false, Nat.reduceEqDiff, add_zero, zero_add] at hi
    rw [map_zsmul] at hi
    exact hi
  · simpa only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.of_apply,
      totalChernClass_apply,
      (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).one_evenSingularCohomology,
      dite_true, dite_false, Nat.reduceEqDiff, smul_zero, add_zero, zero_add, eq_rec_constant]
      using congrArg (fun a : projectiveEvenCohomology n ↦ a 2) h
  · simpa only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.of_apply,
      totalChernClass_apply,
      (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).one_evenSingularCohomology,
      dite_true, dite_false, Nat.reduceEqDiff, smul_zero, add_zero, zero_add, eq_rec_constant]
      using congrArg (fun a : projectiveEvenCohomology n ↦ a 3) h

/-- The mixed example includes a negative twist and the trivial summand: its three positive
coefficients are `h`, `-2 h²` and `0`. -/
theorem totalChernClass_twistSumCore_neg_one_zero_two :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) ![-1, 0, 2]).Fiber
        (EuclideanSpace ℂ (Fin 3)) =
      1 + evenHyperplaneClass n - 2 * evenHyperplaneClass n ^ 2 := by
  rw [totalChernClass_twistSumCore_expanded (n := n) ![-1, 0, 2]]
  norm_num [zsmul_eq_mul, sub_eq_add_neg]

/-- Three degree-two twists have positive coefficients `6 h`, `12 h²` and `8 h³`. -/
theorem totalChernClass_twistSumCore_two :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) (fun _ : Fin 3 ↦ (2 : ℤ))).Fiber
        (EuclideanSpace ℂ (Fin 3)) =
      1 + 6 * evenHyperplaneClass n + 12 * evenHyperplaneClass n ^ 2 +
        8 * evenHyperplaneClass n ^ 3 := by
  rw [totalChernClass_twistSumCore_expanded (n := n) (fun _ : Fin 3 ↦ (2 : ℤ))]
  norm_num [zsmul_eq_mul]

/-! ### Restriction to the actual closed Enriques zero set -/

/-- The actual inclusion of the common zero set of the native three quadrics in projective
five-space, equipped with the subspace topology. -/
@[expose]
def enriquesZeroSetInclusion : C(enriquesZeroSet, ℙ ℂ (Fin 6 → ℂ)) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- This is a closed inclusion of the actual zero set, by the landed projective zero-locus
closedness theorem; no zero-locus atlas or intrinsic normal identification is assumed. -/
theorem isClosedEmbedding_enriquesZeroSetInclusion :
    Topology.IsClosedEmbedding enriquesZeroSetInclusion :=
  by
    change Topology.IsClosedEmbedding
      (Subtype.val : (complexProjectiveZeroLocus enriquesQuadric) → ℙ ℂ (Fin 6 → ℂ))
    exact (isClosed_complexProjectiveZeroLocus enriquesQuadric).isClosedEmbedding_subtypeVal

/-- The actual native three-quadric zero set is compact as a closed subset of projective space. -/
instance compactSpace_enriquesZeroSet : CompactSpace enriquesZeroSet := by
  change CompactSpace (complexProjectiveZeroLocus enriquesQuadric)
  exact isCompact_iff_compactSpace.mp (isCompact_complexProjectiveZeroLocus enriquesQuadric)

/-- The positive hyperplane class pulled back along the actual closed inclusion, in even
integral cohomology. -/
def enriquesEvenHyperplaneClass : ⨁ i : ℕ,
    ((TopCat.of enriquesZeroSet).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i) : Type) :=
  TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom enriquesZeroSetInclusion)
    (evenHyperplaneClass 5)

/-- The ordered weighted model bundle restricted to the actual Enriques zero set has the same
three-factor formula with the hyperplane class pulled back along its closed inclusion. -/
theorem totalChernClass_enriques_twistSumCore (k : Fin 3 → ℤ) :
    totalChernClass (Fin 3 → ℂ)
        ((enriquesZeroSetInclusion : enriquesZeroSet → ℙ ℂ (Fin 6 → ℂ)) *ᵖ
          (twistSumCore (𝕜 := ℂ) (n := 5) k).Fiber) (EuclideanSpace ℂ (Fin 3)) =
      ∏ i : Fin 3, (1 + k i • enriquesEvenHyperplaneClass) := by
  rw [totalChernClass_pullback, totalChernClass_twistSumCore, map_prod]
  simp only [map_add, map_one, map_zsmul, enriquesEvenHyperplaneClass]

/-- The quadratic model on the actual native Enriques zero set has Chern terms `6 h`, `12 h²`
and `8 h³`, where `h` is the pulled-back marked hyperplane class. -/
theorem totalChernClass_enriques_twistSumCore_two :
    totalChernClass (Fin 3 → ℂ)
        ((enriquesZeroSetInclusion : enriquesZeroSet → ℙ ℂ (Fin 6 → ℂ)) *ᵖ
          (twistSumCore (𝕜 := ℂ) (n := 5) (fun _ : Fin 3 ↦ (2 : ℤ))).Fiber)
        (EuclideanSpace ℂ (Fin 3)) =
      1 + 6 * enriquesEvenHyperplaneClass + 12 * enriquesEvenHyperplaneClass ^ 2 +
        8 * enriquesEvenHyperplaneClass ^ 3 := by
  rw [totalChernClass_pullback, totalChernClass_twistSumCore_two]
  simp only [map_add, map_one, map_mul, map_ofNat, map_pow, enriquesEvenHyperplaneClass]

end Projectivization
