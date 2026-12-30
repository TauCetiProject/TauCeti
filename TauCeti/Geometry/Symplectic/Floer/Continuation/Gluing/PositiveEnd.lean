/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Sobolev.Cylinder.Reflection
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Reflection
import TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection

/-!
# Continuation cylinders breaking at the positive end are glued

Let `v` be a continuation cylinder from `x₀` to `x` for a homotopy from `(H₋, J₋)` to `(H₊, J₊)`,
and `u` a connecting trajectory of the positive end `(H₊, J₊)` from `x` to `x₁`. Continuation
cylinders `w_k` from `x₀` to `x₁` converge to the broken cylinder `(v, u)` with necks of length
`2 R_k → ∞` if `w_k → v` and `w_k(· + (2 R_k, 0)) → u`, pointwise. This file proves that such `w_k`
eventually lie in the glued family `(w_R + ξ_R)(· - (R, 0))`, where
`w_R = TauCeti.Floer.preglue x v u R`. The translation by `-R` moves the piece `v`, which `w_R`
carries near `s = -R`, back to its place near `s = 0`.

This is the counterpart of `TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Surjectivity`,
where a trajectory breaks off at the negative end. The once-broken cylinders of the two kinds are
counted by the two sides of the identity `∂₋ Φ = Φ ∂₊` for the continuation map `Φ`. As there, the
sections `ξ_R` in `W^{1,q}(ℝ × S¹, V)` are given, and their uniqueness is a hypothesis: for large
`R`, every section `η` in a ball of radius independent of `R` with `lu (η (zu + (R, 0))) = 0`, for
which `(w_R + η)(· - (R, 0))` is a continuation cylinder from `x₀` to `x₁`, equals `ξ_R`. It is not
assumed that such an `η` exists, nor that `ξ_R` is one.

The proof reflects the cylinder by `z ↦ -z`. This turns the homotopy into one from
`(-H₊(-t), J₊(-t))` to `(-H₋(-t), J₋(-t))`, the trajectory `u` into one of the negative end of the
reflected homotopy (`TauCeti.SymplecticForm.IsConnectingTrajectory.comp_neg`), and the pre-glued
maps into pre-glued maps (`TauCeti.Floer.preglue_neg`). It acts on `W^{1,q}(ℝ × S¹, V)` by the
isometry `TauCeti.CylinderSobolev.reflection`, so the hypothesis on the `ξ_R` is preserved.

## Main results

* `TauCeti.SymplecticForm.`
  `eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet_atTop`:
  if the `w_k` cross the hyperplane of the constraint where `u` does, then `w_k` is the glued
  cylinder of parameter `R_k` for large `k`.
* `TauCeti.SymplecticForm.`
  `exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet_atTop`:
  if `u` crosses the hyperplane transversely, this holds in general, after a change of the `R_k` by
  a null sequence.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on gluing and on continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and on continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 11, on the invariance of Floer homology.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R₀ : ℝ} {B : Set V}
  {u₀ u v : ℝ × ℝ → V} {x₀ x x₁ : ℝ → V} {Mm Mp : ℝ≥0}

/-- The reflection of continuation cylinders, for data without a component `K_s`. -/
private theorem comp_neg_mem_connectingCylinderSet_zero_iff
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) {w : ℝ × ℝ → V} {xm xp : ℝ → V} :
    (fun z ↦ w (-z)) ∈ ω.connectingCylinderSet (fun z ↦ J (-z)) (fun _ _ ↦ 0)
        (fun z y ↦ -H (-z) y) B (fun t ↦ xp (-t)) (fun t ↦ xm (-t)) ↔
      w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp := by
  simpa only [neg_zero] using
    comp_neg_mem_connectingCylinderSet_iff (ω := ω) (J := J) (Ks := fun _ _ ↦ 0) (Kt := H) (B := B)
      (xm := xm) (xp := xp) (u := w) (fun _ _ ↦ rfl) hHper

/-- The reflection of a corrected pre-glued map, translated by `R`, is the corrected pre-glued map
of the reflected pieces, translated by `-R`. -/
private theorem preglue_add_continuousValue_reflection {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) (R : ℝ) (η : W1p V q) (z : ℝ × ℝ) :
    preglue (fun t ↦ x (-t)) (fun z ↦ u (-z)) (fun z ↦ v (-z)) R (-z + (R, 0)) +
        continuousValue q η (-z + (R, 0)) =
      preglue x v u R (z - (R, 0)) + continuousValue q (reflection V q 0 η) (z - (R, 0)) := by
  rw [← preglue_neg, continuousValue_reflection hq hqt, Prod.mk_zero_zero, zero_sub, neg_sub',
    neg_add', neg_neg, sub_neg_eq_add]

/-- The uniqueness of the corrections passes to the reflected data. -/
private theorem eventually_forall_eq_reflection_of_comp_neg
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {r : ℝ} {ξ : ℝ → W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V q,
      lu (continuousValue q η (zu + (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x v u R (z - (R, 0)) + continuousValue q η (z - (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ → η = ξ R) :
    ∀ᶠ R in atTop, ∀ η : W1p V q,
      lu (continuousValue q η (-zu - (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue (fun t ↦ x (-t)) (fun z ↦ u (-z)) (fun z ↦ v (-z)) R (z + (R, 0)) +
            continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet (fun z ↦ J (-z)) (fun _ _ ↦ 0) (fun z y ↦ -H (-z) y) B
            (fun t ↦ x₁ (-t)) (fun t ↦ x₀ (-t)) → η = reflection V q 0 (ξ R) := by
  filter_upwards [hξ] with R hR η hη hηr hmem
  rw [← hR (reflection V q 0 η) ?_ ((reflection V q 0).norm_map η |>.trans_le hηr) ?_,
    reflection_reflection]
  · rwa [continuousValue_reflection hq hqt, Prod.mk_zero_zero, zero_sub, neg_add']
  · rw [← comp_neg_mem_connectingCylinderSet_zero_iff hHper]
    simpa only [← preglue_add_continuousValue_reflection hq hqt, neg_neg] using hmem

variable
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R₀ u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hp t) (x t)) t)
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x)
  (hu : ω.IsConnectingTrajectory Hp Jp B x x₁ u)
include hcyl hH hHper hJ hJper hB hJt hLm hLp hndm hndp hx₀ hx hx₁ hv hu

/-- **Continuation cylinders breaking at the positive end are eventually glued ones.** Let `v` be a
continuation cylinder from `x₀` to `x` and `u` a connecting trajectory of the positive end from `x`
to `x₁`, where the orbits of both ends in `B` are nondegenerate. Let `w k` be continuation cylinders
from `x₀` to `x₁` such that `w k` tends to `v`, and its translate by `-2 R k` to `u`, pointwise,
where `R k → ∞`, and which cross the hyperplane `lu = lu (u zu)` where `u` does.

Suppose that, for large `R`, a section `η` of norm at most `r` in `W^{1,q}` with
`lu (η (zu + (R, 0))) = 0` corrects the pre-glued map to a continuation cylinder from `x₀` to `x₁`
only if `η = ξ R`. Then `w k` is the glued cylinder of parameter `R k` for all large `k`. -/
theorem eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet_atTop
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (hR : Tendsto R l atTop)
    (hwv : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (v z)))
    (hwu : ∀ z, Tendsto (fun k ↦ w k (z + (2 * R k, 0))) l (𝓝 (u z))) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ}
    (hcross : ∀ᶠ k in l, lu (w k (zu + (2 * R k, 0))) = lu (u zu))
    {r : ℝ} (hr : 0 < r) {ξ : ℝ → W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V q,
      lu (continuousValue q η (zu + (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x v u R (z - (R, 0)) + continuousValue q η (z - (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ → η = ξ R) :
    ∀ᶠ k in l, ∀ z, w k z = preglue x v u (R k) (z - (R k, 0)) +
      continuousValue q (ξ (R k)) (z - (R k, 0)) := by
  have hHm := hcyl.periodic_hamiltonian_neg hHper
  have hHp := hcyl.periodic_hamiltonian_pos hHper
  have hz (k : ι) (z : ℝ × ℝ) : -(z - (2 * R k, 0)) = -z + (2 * R k, 0) := by
    rw [neg_sub', sub_neg_eq_add]
  have key := eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet
    (by simpa only [neg_zero] using hcyl.comp_neg) hH.uncurry_neg_comp_neg
    (fun s t ↦ Periodic.comp_neg (f := fun t y ↦ -H (-s, t) y) (fun t ↦ by simp only [hHper]) t)
    (contDiff_almostComplex_comp_neg hJ)
    (fun s t ↦ Periodic.comp_neg (f := fun t ↦ J (-s, t)) (hJper (-s)) t) hB (fun z ↦ hJt (-z))
    (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hLp)
    (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hLm)
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hLp _
      ((hcyl.contDiff_endData_pos hJ hH).2.of_le (by simp)) hHp hndp)
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hLm _
      ((hcyl.contDiff_endData_neg hJ hH).2.of_le (by simp)) hHm hndm)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₁)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₀)
    (hu.comp_neg hHp) ((comp_neg_mem_connectingCylinderSet_zero_iff hHper).2 hv)
    (w := fun k z ↦ w k (-z))
    (fun k ↦ (comp_neg_mem_connectingCylinderSet_zero_iff hHper).2 (hw k)) hR
    (fun z ↦ by simpa only [hz] using hwu (-z)) (fun z ↦ hwv (-z)) hq hqt (zu := -zu) (lu := lu)
    (by simpa only [hz, neg_neg] using hcross) hr
    (eventually_forall_eq_reflection_of_comp_neg hHper hq hqt hξ)
  filter_upwards [key] with k hk z
  simpa only [neg_neg, preglue_add_continuousValue_reflection hq hqt, reflection_reflection]
    using hk (-z)

/-- **Continuation cylinders breaking at the positive end are eventually glued ones, with a slightly
different neck.** Compare
`eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet_atTop`: here the `w k` need
not cross the hyperplane at the prescribed point. As the hyperplane is transverse to `u`, they cross
it nearby, and correcting `R k` by a null sequence `s k` moves the crossing to that point. -/
theorem exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet_atTop
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (hR : Tendsto R l atTop)
    (hwv : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (v z)))
    (hwu : ∀ z, Tendsto (fun k ↦ w k (z + (2 * R k, 0))) l (𝓝 (u z))) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ}
    (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    {r : ℝ} (hr : 0 < r) {ξ : ℝ → W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V q,
      lu (continuousValue q η (zu + (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x v u R (z - (R, 0)) + continuousValue q η (z - (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ → η = ξ R) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ z, w k z = preglue x v u (R k - s k) (z - (R k - s k, 0)) +
        continuousValue q (ξ (R k - s k)) (z - (R k - s k, 0)) := by
  have hHm := hcyl.periodic_hamiltonian_neg hHper
  have hHp := hcyl.periodic_hamiltonian_pos hHper
  have hz (k : ι) (z : ℝ × ℝ) : -(z - (2 * R k, 0)) = -z + (2 * R k, 0) := by
    rw [neg_sub', sub_neg_eq_add]
  obtain ⟨s, hs, key⟩ := exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet
    (by simpa only [neg_zero] using hcyl.comp_neg) hH.uncurry_neg_comp_neg
    (fun s t ↦ Periodic.comp_neg (f := fun t y ↦ -H (-s, t) y) (fun t ↦ by simp only [hHper]) t)
    (contDiff_almostComplex_comp_neg hJ)
    (fun s t ↦ Periodic.comp_neg (f := fun t ↦ J (-s, t)) (hJper (-s)) t) hB (fun z ↦ hJt (-z))
    (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hLp)
    (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hLm)
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hLp _
      ((hcyl.contDiff_endData_pos hJ hH).2.of_le (by simp)) hHp hndp)
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hLm _
      ((hcyl.contDiff_endData_neg hJ hH).2.of_le (by simp)) hHm hndm)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₁)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₀)
    (hu.comp_neg hHp) ((comp_neg_mem_connectingCylinderSet_zero_iff hHper).2 hv)
    (w := fun k z ↦ w k (-z))
    (fun k ↦ (comp_neg_mem_connectingCylinderSet_zero_iff hHper).2 (hw k)) hR
    (fun z ↦ by simpa only [hz] using hwu (-z)) (fun z ↦ hwv (-z)) hq hqt (zu := -zu) (lu := lu)
    (by simpa [fderiv_comp_neg] using hlu) hr
    (eventually_forall_eq_reflection_of_comp_neg hHper hq hqt hξ)
  refine ⟨s, hs, ?_⟩
  filter_upwards [key] with k hk z
  simpa only [neg_neg, preglue_add_continuousValue_reflection hq hqt, reflection_reflection]
    using hk (-z)

end TauCeti.SymplecticForm
