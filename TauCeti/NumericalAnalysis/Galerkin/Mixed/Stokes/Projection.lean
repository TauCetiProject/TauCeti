/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Stokes.Stability
public import TauCeti.NumericalAnalysis.Parabolic.Projection
public import TauCeti.Analysis.Sobolev.W1p.Divergence.Zero
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The Stokes projection

The Stokes projection preserves the momentum functional on discrete velocity tests
and the divergence moments on discrete pressure tests. Thus it takes a weak solution
to a Galerkin solution with the same load. We characterize the Ritz projection of the
full mixed form for any discrete pressure subspace of L². In `Submodule.stokesSpace`
the pressure tests are the mean-zero elements of the L² image of the discrete H¹ space.

The signs of the two divergence terms are opposite, so testing a pair against
itself gives the velocity energy. Uniform Stokes stability rules out a remaining
pressure nullspace. The resulting nondegeneracy is the hypothesis of
`TauCeti.exists_continuousLinearMap_isRitzProjection` for finite-dimensional pairs.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Proposition 50.1 and §§53–54.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TauCeti
open scoped RealInnerProductSpace

variable {ι I : Type*} [Fintype ι] {Ω : Opens (EuclideanSpace ℝ ι)}

local notation "E" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Ω : Set E)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2
local notation "Y" => Lp ℝ 2 μ
local notation "Z" => (ι → V) × Y
local notation "G(" v ")" =>
  (WithLp.toLp 2 (fun i : ι ↦ W1p.gradient ((v) i : H)) : PiLp 2 (fun _ : ι ↦ Lp E 2 μ))
local notation "pair(" v ", " q ")" =>
  (∫ x in (Ω : Set E), (∑ i : ι, W1p.gradient ((v) i : H) x i) * (q) x)

namespace TopologicalSpace.Opens

open ContinuousLinearMap

variable (Ω) in
/-- The unit-viscosity Stokes form on H¹₀ velocities and L² pressures, with
a plus sign on the divergence constraint. -/
def stokesForm : Z →L[ℝ] Z →L[ℝ] ℝ :=
  let u := fst ℝ (ι → V) Y
  let p := snd ℝ (ι → V) Y
  let D := W1p0.divergenceL ∘L u
  let g := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ Lp E 2 μ)).symm.toContinuousLinearMap ∘L
    piMap (fun _ : ι ↦ W1p.gradient ∘L (W1p0 volume Ω 2).subtypeL) ∘L u
  let A : Z →L[ℝ] Z →L[ℝ] ℝ := (innerSL ℝ).bilinearComp g g
  let B : Z →L[ℝ] Z →L[ℝ] ℝ := (innerSL ℝ).bilinearComp p D
  -- Cache the product instances through the nested Sobolev subspaces.
  letI : SeminormedAddCommGroup Z := inferInstance
  letI : NormedSpace ℝ Z := inferInstance
  A - B + B.flip

/-- Evaluation of the mixed form in terms of the velocity gradients and divergences. -/
@[simp] theorem stokesForm_apply (x y : Z) :
    Ω.stokesForm x y = ⟪G(x.1), G(y.1)⟫ - ⟪x.2, W1p0.divergenceL y.1⟫ +
      ⟪y.2, W1p0.divergenceL x.1⟫ := (rfl)

end TopologicalSpace.Opens

variable [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))]

namespace Submodule

/-- The Stokes trial space with each velocity component in `S` and pressure in the
mean-zero part of the L² image of `Q`. -/
def stokesSpace (S : Submodule ℝ V) (Q : Submodule ℝ H) : Submodule ℝ Z :=
  (pi Set.univ fun _ : ι ↦ S).prod (Q.map W1p.value.toLinearMap ⊓ Measure.meanZeroL2 μ ℝ)

/-- Product description of the discrete Stokes space. -/
theorem stokesSpace_def {S : Submodule ℝ V} {Q : Submodule ℝ H} :
    S.stokesSpace Q =
      (pi Set.univ fun _ : ι ↦ S).prod
        (Q.map W1p.value.toLinearMap ⊓ Measure.meanZeroL2 μ ℝ) := (rfl)

/-- Membership in the Stokes space records a discrete representative of the pressure. -/
@[simp] theorem mem_stokesSpace_iff {S : Submodule ℝ V} {Q : Submodule ℝ H} {x : Z} :
    x ∈ S.stokesSpace Q ↔ (∀ i, x.1 i ∈ S) ∧
      (∃ q : H, q ∈ Q ∧ W1p.value q = x.2) ∧ x.2 ∈ Measure.meanZeroL2 μ ℝ := by
  rw [stokesSpace_def, mem_prod, mem_pi, mem_inf, mem_map]
  simp only [Set.mem_univ, forall_const, ContinuousLinearMap.coe_coe]

/-- Finite-dimensional component spaces give a finite-dimensional Stokes space. -/
instance finiteDimensional_stokesSpace {S : Submodule ℝ V} {Q : Submodule ℝ H}
    [hS : FiniteDimensional ℝ S] [FiniteDimensional ℝ Q] :
    FiniteDimensional ℝ (S.stokesSpace Q) := by
  apply Module.Finite.iff_fg.mpr
  rw [stokesSpace_def]
  apply (fg_pi fun _ ↦ Module.Finite.iff_fg.mp hS).prod
  exact Module.Finite.iff_fg.mp (finiteDimensional_of_le inf_le_left)

end Submodule

namespace TauCeti

omit [IsFiniteMeasure μ] in
/-- A discrete pair is a Ritz projection for the Stokes form exactly when its momentum
functional agrees with the given pair's on velocity tests with components in `S`
and its divergence moments agree on pressure tests in `P`. -/
theorem isRitzProjection_stokesForm_iff {S : Submodule ℝ V} {P : Submodule ℝ Y} {x y : Z} :
    IsRitzProjection Ω.stokesForm ((Submodule.pi Set.univ fun _ : ι ↦ S).prod P) x y ↔
      y ∈ (Submodule.pi Set.univ fun _ : ι ↦ S).prod P ∧
      (∀ v : ι → V, (∀ i, v i ∈ S) →
        ⟪G(x.1), G(v)⟫ - pair(v, x.2) = ⟪G(y.1), G(v)⟫ - pair(v, y.2)) ∧
      (∀ q ∈ P, pair(x.1, q) = pair(y.1, q)) := by
  have he (z : Z) (v : ι → V) (p : Y) :
      Ω.stokesForm z (v, p) = ⟪G(z.1), G(v)⟫ - pair(v, z.2) + pair(z.1, p) := by
    rw [Opens.stokesForm_apply]
    simp only [W1p0.divergenceL_apply, W1p.inner_divergenceL]
  constructor
  · intro h
    refine ⟨h.mem, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
    · have hm : (v, (0 : Y)) ∈ (Submodule.pi Set.univ fun _ : ι ↦ S).prod P :=
        Submodule.mem_prod.mpr ⟨Submodule.mem_pi.mpr fun i _ ↦ hv i, P.zero_mem⟩
      simpa only [Opens.stokesForm_apply, inner_zero_left, add_zero, W1p0.divergenceL_apply,
        W1p.inner_divergenceL] using (h.apply_eq _ hm).symm
    · have hm : ((0 : ι → V), q) ∈ (Submodule.pi Set.univ fun _ : ι ↦ S).prod P :=
        Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, hq⟩
      have hp := (h.apply_eq _ hm).symm
      simp only [Opens.stokesForm_apply, map_zero, inner_zero_right, PiLp.inner_apply,
        Pi.zero_apply, ZeroMemClass.coe_zero, Finset.sum_const_zero,
        sub_zero, zero_add] at hp
      simpa only [W1p0.divergenceL_apply, W1p.inner_divergenceL] using hp
  · rintro ⟨hm, hv, hp⟩
    refine ⟨hm, ?_⟩
    rintro ⟨v, p⟩ h
    obtain ⟨hs, hq⟩ := Submodule.mem_prod.mp h
    rw [he, he, hv v (fun i ↦ Submodule.mem_pi.mp hs i (Set.mem_univ i)), hp p hq]

/-- A pair `y` is a Stokes Ritz projection of `x` onto `S.stokesSpace Q` exactly when
it belongs to that space, its momentum functional agrees with that of `x` on velocity
tests with components in `S`, and its divergence moments agree with those of `x` against
mean-zero pressures in `Q`. -/
theorem isRitzProjection_stokesForm_stokesSpace_iff {S : Submodule ℝ V} {Q : Submodule ℝ H}
    {x y : Z} :
    IsRitzProjection Ω.stokesForm (S.stokesSpace Q) x y ↔
      y ∈ S.stokesSpace Q ∧
      (∀ v : ι → V, (∀ i, v i ∈ S) →
        ⟪G(x.1), G(v)⟫ - pair(v, x.2) = ⟪G(y.1), G(v)⟫ - pair(v, y.2)) ∧
      (∀ q ∈ Q, (∫ t in (Ω : Set E), W1p.value q t) = 0 →
        pair(x.1, W1p.value q) = pair(y.1, W1p.value q)) := by
  rw [Submodule.stokesSpace_def, isRitzProjection_stokesForm_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h q hq hz
    exact h (W1p.value q) ⟨⟨q, hq, rfl⟩, Measure.mem_meanZeroL2_iff.mpr hz⟩
  · rintro h _ ⟨⟨q, hq, rfl⟩, hz⟩
    exact h q hq (Measure.mem_meanZeroL2_iff.mp hz)

end TauCeti

namespace TopologicalSpace.Opens.IsUniformStokesStable

/-- On each member of a stable family the Stokes form has trivial left kernel.
In particular `IsRitzProjection.unique` applies without any dimension restriction. -/
theorem eq_zero_of_forall_stokesForm_eq_zero {S : I → Submodule ℝ V} {Q : I → Submodule ℝ H}
    (h : Ω.IsUniformStokesStable S Q) (n : I)
    (x : Z) (hx : x ∈ (S n).stokesSpace (Q n))
    (hzero : ∀ y ∈ (S n).stokesSpace (Q n), Ω.stokesForm x y = 0) : x = 0 := by
  obtain ⟨_, ⟨q, hq, he⟩, hz⟩ := Submodule.mem_stokesSpace_iff.mp hx
  have htest := hzero x hx
  rw [stokesForm_apply, sub_add_cancel, inner_self_eq_zero] at htest
  have hu : x.1 = 0 := by
    funext i
    let : Nonempty ι := ⟨i⟩
    apply W1p0.eq_zero_of_gradient_eq_zero (by simp)
    simpa only [PiLp.toLp_apply, PiLp.zero_apply] using congrArg (· i) htest
  refine Prod.ext hu (he.symm.trans ?_)
  rw [← he] at hz
  suffices q = 0 by simp only [this, map_zero, Prod.snd_zero]
  apply h.eq_zero_of_forall_setIntegral_eq_zero hq (Measure.mem_meanZeroL2_iff.mp hz)
  intro v hv
  have hm : (v, (0 : Y)) ∈ (S n).stokesSpace (Q n) :=
    Submodule.mem_stokesSpace_iff.mpr ⟨hv, ⟨0, (Q n).zero_mem, map_zero _⟩, Submodule.zero_mem _⟩
  simpa only [stokesForm_apply, htest, inner_zero_left, add_zero, zero_sub, neg_eq_zero,
    ← he, W1p0.divergenceL_apply, W1p.inner_divergenceL] using hzero _ hm

end TopologicalSpace.Opens.IsUniformStokesStable
