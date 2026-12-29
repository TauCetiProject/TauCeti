/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The moduli space of continuation cylinders between two orbits

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data on the
cylinder and `B ⊆ V`. The data of a continuation map depend on `s`, so, unlike connecting
trajectories, the Floer cylinders of these data from `x₋` to `x₊` are not permuted by translations,
and their moduli space is the space of the cylinders themselves.

* `TauCeti.SymplecticForm.connectingCylinderSpace` is the space of the Floer cylinders in `B` from
  `x₋` to `x₊`, a subspace of `C(ℝ × ℝ, V)` with the compact-open topology. As such it is Hausdorff
  and second countable. Its elements are those of `TauCeti.SymplecticForm.connectingCylinderSet`
  (`TauCeti.SymplecticForm.connectingCylinderSpaceEquiv`).
* **Uniform closeness.** For a homotopy of Hamiltonians which is cylindrical near the ends, with
  `J` tamed by `ω` on the compact set `B`, with the one-periodic orbits of the Hamiltonians `H₋` and
  `H₊` of the ends in `B` nondegenerate and their suspended vector fields globally Lipschitz, the
  cylinders near `u` in the compact-open topology are uniformly close to `u` on the whole cylinder
  (`TauCeti.SymplecticForm.eventually_nhds_connectingCylinderSpace_forall_norm_sub_le`). Indeed all
  these cylinders satisfy one energy bound, so a sequence that converges to `u` on compact sets
  converges in `C¹` there, and since its ends are those of `u`, no energy is lost at the ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the moduli spaces of continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11.
-/

public section

open Filter Function Set
open scoped NNReal Topology Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **moduli space of Floer cylinders** from `x₋` to `x₊` with values in `B`, for the data
`(J, K_s, K_t)`: the subset of the space `C(ℝ × ℝ, V)` of continuous maps, with the compact-open
topology, that consists of the elements of `TauCeti.SymplecticForm.connectingCylinderSet`. -/
def connectingCylinderSpace (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (B : Set V) (xm xp : ℝ → V) : Set C(ℝ × ℝ, V) :=
  {u | ⇑u ∈ ω.connectingCylinderSet J Ks Kt B xm xp}

@[simp]
theorem mem_connectingCylinderSpace {ω : SymplecticForm V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V} {xm xp : ℝ → V}
    {u : C(ℝ × ℝ, V)} :
    u ∈ ω.connectingCylinderSpace J Ks Kt B xm xp ↔ ⇑u ∈ ω.connectingCylinderSet J Ks Kt B xm xp :=
  Iff.rfl

/-- The elements of the moduli space are the Floer cylinders from `x₋` to `x₊`, which are
continuous. -/
def connectingCylinderSpaceEquiv {ω : SymplecticForm V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V}
    {xm xp : ℝ → V} :
    ω.connectingCylinderSpace J Ks Kt B xm xp ≃ ω.connectingCylinderSet J Ks Kt B xm xp where
  toFun u := ⟨u.val, mem_connectingCylinderSpace.1 u.property⟩
  invFun u := ⟨⟨u.val, by
    obtain ⟨E, hu⟩ := (mem_connectingCylinderSet.1 u.property).1
    exact (contDiff_of_mem_floerCylinderSet (n := 1) hu).continuous⟩,
    mem_connectingCylinderSpace.2 u.property⟩

@[simp]
theorem coe_connectingCylinderSpaceEquiv {ω : SymplecticForm V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V}
    {xm xp : ℝ → V} (u : ω.connectingCylinderSpace J Ks Kt B xm xp) :
    (connectingCylinderSpaceEquiv u : ℝ × ℝ → V) = u.val :=
  (rfl)

@[simp]
theorem coe_connectingCylinderSpaceEquiv_symm {ω : SymplecticForm V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V}
    {xm xp : ℝ → V} (u : ω.connectingCylinderSet J Ks Kt B xm xp) :
    ⇑(connectingCylinderSpaceEquiv.symm u).val = u :=
  (rfl)

end Defs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ : ℝ × ℝ → V} {xm xp : ℝ → V} {Mm Mp : ℝ≥0}

/-- **Nearby continuation cylinders are uniformly close.** Let `H` be a smooth homotopy and `J` a
smooth family of almost complex structures, of period one in `t` and cylindrical near the ends, with
`J` tamed by `ω` on the compact set `B`. Let the suspended vector fields of `H₋` and `H₊` be
globally Lipschitz, let the one-periodic orbits of `H₋` and `H₊` in `B` be nondegenerate, and let
`x₋` and `x₊` be orbits of `H₋` and `H₊`. Then the Floer cylinders in `B` from `x₋` to `x₊` that are
uniformly within `ε > 0` of one of them, `u`, form a neighbourhood of `u` in the compact-open
topology. -/
theorem eventually_nhds_connectingCylinderSpace_forall_norm_sub_le
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (u : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm xp) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ∀ z, ‖v.val z - u.val z‖ ≤ ε := by
  by_contra hcon
  obtain ⟨v, hv, hvε⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt hxm
    hxp
  have hmem (n : ℕ) := mem_connectingCylinderSpace.1 (v n).property
  have hu := mem_connectingCylinderSpace.1 u.property
  -- A subsequence converges in `C¹` on compact sets, to `u`.
  obtain ⟨φ, hφ, f, hf, hlim, hdlim⟩ := exists_subseq_tendstoLocallyUniformly_floerCylinderSet
    contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt fun n ↦ hE (hmem n)
  have hvu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
    ((continuous_subtypeVal.tendsto u).comp hv)
  have hfu : f = u.val := funext fun z ↦ tendsto_nhds_unique
    (TendstoLocallyUniformly.tendsto_at hlim z)
    ((TendstoLocallyUniformly.tendsto_at hvu z).comp hφ.tendsto_atTop)
  subst hfu
  -- The ends of the cylinders are those of `u`, so the convergence is uniform. The lemma on limits
  -- is for families of data; here the family is constant.
  obtain ⟨-, -, hunif⟩ := eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq
    (c := fun _ ↦ ()) (c₀ := ()) (fun _ : Unit ↦ hcyl) (fun _ ↦ contDiff_const) (fun _ ↦ hH)
    (fun _ ↦ hJ) (fun _ _ _ ↦ rfl) (fun _ ↦ hHper) (fun _ ↦ hJper) hB (fun _ ↦ hJt)
    (fun n ↦ hE (hmem (φ n))) hf hlim hdlim hLm hLp hndm hndp hxm hxp hxm hxp
    (fun n ↦ (mem_connectingCylinderSet.1 (hmem (φ n))).2.1)
    (fun n ↦ (mem_connectingCylinderSet.1 (hmem (φ n))).2.2) (mem_connectingCylinderSet.1 hu).2.1
    (mem_connectingCylinderSet.1 hu).2.2 rfl rfl
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif ε hε).exists
  exact hvε (φ n) fun z ↦ by simpa [dist_eq_norm'] using (hn z).le

end TauCeti.SymplecticForm
