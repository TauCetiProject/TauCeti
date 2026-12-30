/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Compactification
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Chart
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter.End
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.FloerPlanes
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The mod-two unit chain is a cycle

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `H` be a smooth one-periodic Hamiltonian, let `J(z, x)` be smooth compatible
almost complex structures on the plane, equal to `J_e(t, x)` far out on the end of the negative PSS
plane, and let `B` be a compact set in which all one-periodic orbits of `H` are nondegenerate. The
unit chain `TauCeti.SymplecticForm.pssUnitChain` counts, modulo two, the negative PSS planes in `B`
by their outputs. This file proves that it is a cycle of the Floer complex
(`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_eq_zero`) under two conditions:

* **The a priori bound.** The planes in `B` whose output has degree at least `n - 1`, and the
  connecting trajectories in `B` along which the degree increases by at most one, lie in a compact
  set `B₀` of which `B` is a neighbourhood. Without a bound, a family of planes may leave `B`.
* **Regularity.** The linearized operators on `W^{1,2}` of the planes in `B`, and of the
  nonstationary connecting trajectories in `B` of `(H, J_e)`, are onto.

Let `x` be an orbit of degree `n - 1`. The planes with output `x` form a one-dimensional manifold,
and `TauCeti.SymplecticForm.CompactifiedPlaneSpace` adds the once-broken planes to it. By the gluing
theorem `TauCeti.SymplecticForm.exists_isOpenEmbedding_floerPlaneSpace`, applied to the reversed
data `-H(-t)` and `J_e(-t)`, each once-broken plane is the limit of exactly one end
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_planeBreakingFilter`). So the
compactified space is a compact one-dimensional manifold with boundary the once-broken planes
(`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedPlaneSpace_boundary_eq`), and their number
is even (`TauCeti.SymplecticForm.even_natCard_brokenPlaneSpace`). This number is, modulo two, the
coefficient at `x` of the differential of the unit chain
(`TauCeti.SymplecticForm.floerMatrix_mulVec_planeUnitChain_apply`).

The gluing theorem is available for the perturbation of the PSS plane given by `H`, so the results
here are for `K = negative.perturbation H`, and not for every `K` which is `H(t) dt` far out on the
end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the one-dimensional moduli spaces of PSS planes.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the unit of the pair-of-pants product.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  compactified spaces of trajectories as manifolds with boundary.
-/

public section

open Filter Function Matrix Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Ray

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The end of a ray of planes, read on the negative plane.** Let `G_R` be a ray of Floer planes
with output `x` that converges to `u`, and whose ends in the end lift of the positive plane,
translated by `2R`, converge to `z ↦ g(-z)`. If the ray contains all planes close to this limit, in
the same sense, then the image of `atTop` is the filter of the once-broken plane `(g, u)`. -/
private theorem map_atTop_eq_planeBreakingFilter_mk {x : ω.periodicOrbitsIn H B}
    {y : {y : ω.periodicOrbitsIn H B // y ≠ x}} {g : ω.connectingTrajectorySpace H Je B x y.val}
    {u : ω.floerPlaneSpace K J B fun t ↦ y.val.val (-t)} {R₀ : ℝ}
    {G : Ioi R₀ → ω.floerPlaneSpace K J B fun t ↦ x.val (-t)}
    (hGu : Tendsto (fun R ↦ (G R).val) atTop (𝓝 u.val))
    (hGv : Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (2 * R)
      ((G R).val.comp positive.realEndLift)) atTop
        (𝓝 (g.val.comp (-ContinuousMap.id (ℝ × ℝ)))))
    (hnear : ∀ r : ℝ, ∃ U ∈ 𝓝 u.val, ∃ W ∈ 𝓝 (g.val.comp (-ContinuousMap.id (ℝ × ℝ))), ∃ ρ,
      ∀ w : ω.floerPlaneSpace K J B fun t ↦ x.val (-t), ∀ R ≥ ρ, w.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) (2 * R) (w.val.comp positive.realEndLift) ∈ W →
          ∃ R' : Ioi R₀, r < R' ∧ G R' = w) :
    map G atTop =
      planeBreakingFilter (⟨y, Quotient.mk _ g, u⟩ : ω.BrokenPlaneSpace K J Je x) := by
  have hneg (f : C(ℝ × ℝ, V)) :
      (f.comp (-ContinuousMap.id (ℝ × ℝ))).comp (-ContinuousMap.id (ℝ × ℝ)) = f :=
    ContinuousMap.ext fun z ↦ by simp
  have hcont : Continuous fun f : C(ℝ × ℝ, V) ↦ f.comp (-ContinuousMap.id (ℝ × ℝ)) :=
    ContinuousMap.continuous_precomp _
  have hσ : Tendsto (fun R : Ioi R₀ ↦ 2 * R.val) atTop atTop :=
    (tendsto_comp_val_Ioi_atTop.2 tendsto_id).const_mul_atTop two_pos
  refine le_antisymm (tendsto_planeBreakingFilter_mk y g u (tendsto_neg_atTop_atBot.comp hσ) hGu ?_)
    fun S hS ↦ ?_
  · have h := (hcont.tendsto _).comp hGv
    rw [hneg] at h
    exact h.congr fun R ↦ by
      simp only [Function.comp_apply, translationFlow_comp_realEndLift_negative, neg_neg]
  · obtain ⟨r, hr⟩ := mem_atTop_sets.1 (mem_map.1 hS)
    obtain ⟨U, hU, W, hW, ρ, hρ⟩ := hnear r
    refine mem_planeBreakingFilter_mk_iff.2 ⟨U, hU, _, hcont.continuousAt.preimage_mem_nhds hW,
      -(2 * ρ), fun w hwU σ hσ hwW ↦ ?_⟩
    rw [mem_preimage, translationFlow_comp_realEndLift_negative, hneg] at hwW
    obtain ⟨R', hR', h⟩ := hρ w (-σ / 2) (by linarith) hwU
      (by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)])
    exact h ▸ hr R' (Subtype.coe_le_coe.1 hR'.le)

end Ray

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B B₀ : Set F} {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

section Exponent

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Regular planes at every exponent.** If the linearized operator on `W^{1,2}` of a Floer plane
with output `x` is onto, then for `2 ≤ q < ∞` its linearized operator on `W^{1,q}` is onto, with a
kernel of dimension `dim_ℂ F - deg x`. -/
private theorem surjective_floerConformalW1pOperator_and_finrank_ker_eq
    {K : ℂ → F → ℂ →L[ℝ] ℝ} (hq : 2 ≤ q) (hqt : q ≠ ∞) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {hHs : ContDiff ℝ 2 (uncurry H)}
    {x : ω.periodicOrbitsIn H B} {u : ℝ × ℝ → F}
    (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u)
    (hs : Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    Surjective (ω.floerConformalW1pOperator univ cylindricalWeight q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∧
    FiniteDimensional ℝ (ω.floerConformalW1pOperator univ cylindricalWeight q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker ∧
    (Module.finrank ℝ (ω.floerConformalW1pOperator univ cylindricalWeight q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker : ℤ) =
      Module.finrank ℂ F - floerDegree hHs x := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hJeq' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) :=
    apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t)) hKH' hH' hB hJt hJeq'
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  have hJet (t : ℝ) (v : F) (_ : v ∈ B) : ω.Tames (Je (-t) v) :=
    (compatible_endStructure_of_eq (Je := fun t ↦ Je (-t)) (hJc · v) hJeq' t).tames
  obtain ⟨hf, hi⟩ := isFredholm_and_index_eq_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hJc (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4)))
    (hJ.of_le (hle (n := 3))) hu
  obtain ⟨hf', hi'⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPlanes hKH' hH'
    hB (Je := fun t ↦ Je (-t)) hJet hJeq' hL' hnd' hKs hKt hJ (hE _ _ hu) hq hqt hf
  have hs' := (surjective_floerConformalW1pOperator_iff_of_mem_floerPlanes hKH' hH'
    hB (Je := fun t ↦ Je (-t)) hJet hJeq' hL' hnd' hKs hKt hJ (hE _ _ hu) hq hqt hf).2 hs
  exact ⟨hs', hf'.finite_ker,
    (ContinuousLinearMap.index_of_surjective _ hs').symm.trans (hi'.trans hi)⟩

/-- **Reflected regular trajectories at every exponent.** Let `g` be a connecting trajectory of
`(H, J)` between different orbits `x` and `y`. If the linearized operators on `W^{1,2}` of the
nonstationary trajectories of `(H, J)` are onto, then for `2 ≤ q < ∞` that of `z ↦ g(-z)` on
`W^{1,q}`, for the reversed data, is onto with a kernel of dimension `deg y - deg x`. -/
private theorem surjective_floerSobolevOperator_comp_neg_and_finrank_ker_eq
    {J : ℝ → F → AlmostComplexStructure F} (hq : 2 ≤ q) (hqt : q ≠ ∞)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : Periodic H 1) (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    {hH₂ : ContDiff ℝ 2 (uncurry H)} {x y : ω.periodicOrbitsIn H B} (hxy : x ≠ y)
    {g : ℝ × ℝ → F} (hg : ω.IsConnectingTrajectory H J B x y g) :
    Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)) ∧
    (Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)).ker : ℤ) =
      floerDegree hH₂ y - floerDegree hH₂ x := by
  have hH3 : ContDiff ℝ 3 (uncurry H) := hHs.of_le (by simp)
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hH₂ hH
    hnd
  have hJ' : ContDiff ℝ 2 fun p : ℝ × F ↦ (J (-p.1) p.2).toLinearMap.toContinuousLinearMap :=
    (hJ.of_le (by simp)).comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hJper' : Periodic (fun t ↦ J (-t)) 1 := Periodic.comp_neg hJper
  have hd (w : ω.periodicOrbitsIn H B) :=
    ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField
      (periodicOrbitsIn.hasDerivAt w)
  have hndw (w : ω.periodicOrbitsIn H B) := hnd' _
    (Periodic.comp_neg (periodicOrbitsIn.periodic w)) (hd w)
    fun t ↦ periodicOrbitsIn.apply_mem w (-t)
  have hdeg (w : ω.periodicOrbitsIn H B) := orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree hH₂
    hH hL w (hnd _ (periodicOrbitsIn.periodic w) (periodicOrbitsIn.hasDerivAt w)
      (periodicOrbitsIn.apply_mem w))
  have hv := hg.comp_neg hH
  have hns := hv.exists_apply_ne_apply_zero fun h ↦ hxy <| Subtype.ext <| funext fun t ↦ by
    simpa using (congrFun h (-t)).symm
  have hs := hv.surjective_floerSobolevOperator_of_neg_comp_neg hns hH hJper hreg
  refine ⟨(hv.surjective_floerSobolevOperator_iff hω hH3.uncurry_neg_comp_neg hH' hJ' hJper'
    (fun t ↦ hJc (-t)) hL' (hd y) (hndw y) (hd x) (hndw x) le_rfl ENNReal.ofNat_ne_top hq hqt).1 hs,
    ?_⟩
  have hker := hv.finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω
    hH3.uncurry_neg_comp_neg hH' hJ' hJper' (fun t ↦ hJc (-t)) hL' (hd y) (hndw y) (hd x) (hndw x)
    hs hq hqt
  have hker' := hker.trans (congrArg₂ (· - ·) (hdeg x) (hdeg y))
  have : (Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)).ker : ℝ) =
      floerDegree hH₂ y - floerDegree hH₂ x := by
    rw [hker']
    ring
  exact_mod_cast this

end Exponent

/-- The perturbation of the negative PSS plane given by `H` is `H(t) dt` on the part
`s ≤ -max T₀ 2` of the end. -/
private theorem perturbation_negative_eq_smul_of_le {M : Type*} (H : ℝ → M → ℝ) (w : ℂ) (x : M)
    (_ : w ≠ 0) (hw : (negative.endCoord w).re ≤ -max T₀ 2) :
    negative.perturbation H w x = H (negative.endCoord w).im x • negative.endAngularForm w :=
  negative.perturbation_eq_smul_endAngularForm
    (by rw [endSign_negative]; linarith [le_max_right T₀ 2]) x

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : Periodic H 1) (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ z x, ω.Compatible (J z x))
  {hH₂ : ContDiff ℝ 2 (uncurry H)}
  (hreg : ∀ y u, ω.IsFloerPlane (negative.perturbation H) J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
  (hconf : ∀ y : ω.periodicOrbitsIn H B, Module.finrank ℂ F ≤ floerDegree hH₂ y + 1 →
    ∀ u, ω.IsFloerPlane (negative.perturbation H) J B (fun t ↦ y.val (-t)) u → ∀ z, u z ∈ B₀)
  (hconfEnd : ∀ y₀ y₁ : ω.periodicOrbitsIn H B, y₀ ≠ y₁ →
    floerDegree hH₂ y₁ ≤ floerDegree hH₂ y₀ + 1 →
    ∀ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v → ∀ z, v z ∈ B₀)

include hω hH hHs hB hJeq hnd hJ hJc hreg hregEnd hB₀ hB₀B hconf hconfEnd

/-- **The glued planes are all the planes close to a once-broken one.** Let `H` be a smooth
one-periodic Hamiltonian with globally Lipschitz suspended vector field, and let `J(z, x)` be smooth
almost complex structures, compatible with `ω = Im ⟪·, ·⟫`, which on the part `s ≤ -T₀` of the end
of the negative PSS plane are `J_e(t, x)`. Let `B` be a compact set in which all one-periodic orbits
of `H` are nondegenerate. Suppose that the linearized operators on `W^{1,2}` of the Floer planes in
`B` for the perturbation of the negative PSS plane given by `H`, and of the nonstationary connecting
trajectories in `B` of `(H, J_e)`, are onto. Suppose also that the planes in `B` with an output of
degree at least `dim_ℂ F - 1`, and the trajectories in `B` between different orbits along which the
degree increases by at most one, lie in a compact set `B₀` of which `B` is a neighbourhood.

Let `b` be a once-broken plane with output `x`, where `deg x + 1 = dim_ℂ F`. Then there is an open
embedding of a ray `(R₀, ∞)` into the space of planes in `B` with output `x`, such that the sets
containing the end of the ray are those containing all planes close to `b`. -/
theorem exists_isOpenEmbedding_map_atTop_eq_planeBreakingFilter {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hH₂ x + 1 = Module.finrank ℂ F)
    (b : ω.BrokenPlaneSpace (negative.perturbation H) J Je x) :
    ∃ (R₀ : ℝ) (g : Ioi R₀ →
        ω.floerPlaneSpace (negative.perturbation H) J B fun t ↦ x.val (-t)),
      IsOpenEmbedding g ∧ map g atTop = planeBreakingFilter b := by
  have hKH := perturbation_negative_eq_smul_of_le (T₀ := T₀) H
  have hJeqm (ζ : ℝ × ℝ) (hζ : ζ.1 ≤ -max T₀ 2) := hJeq ζ (hζ.trans (neg_le_neg (le_max_left _ _)))
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (n := ⊤) (p := negative) hH hHs τ
  obtain ⟨-, hJe, hJper, hJec⟩ := contDiff_and_periodic_and_compatible_endData_negative hKH hH
    hJeqm (hK 1) (hK Complex.I) hJ hJc
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hH₂ hH
    hnd
  have hHs' : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun t x ↦ -H (-t) x) :=
    (hHs.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨y, g, u, hmem⟩ := b
  obtain ⟨g, rfl⟩ := Quotient.exists_rep g
  have hg := isConnectingTrajectory_val g
  have hu := mem_floerPlaneSpace.1 hmem
  -- The plane is rigid and the trajectory has index one.
  have hne : x ≠ y.val := y.property.symm
  have hy : floerDegree hH₂ y.val = Module.finrank ℂ F :=
    floerDegree_eq_finrank_of_brokenPlaneSpace hω hKH hH hB hJeqm hL hnd (hK 1) (hK Complex.I) hJ
      hJc hreg hregEnd hx ⟨y, Quotient.mk _ g, u, hmem⟩
  obtain ⟨hsu, hfu, hku⟩ := surjective_floerConformalW1pOperator_and_finrank_ker_eq (q := 4)
    (hHs := hH₂) (by norm_num) ENNReal.ofNat_ne_top hω hKH hH hB hJeqm hL hnd (hK 1)
    (hK Complex.I) hJ hJc hu (hreg _ _ hu)
  obtain ⟨hsg, hkg⟩ := surjective_floerSobolevOperator_comp_neg_and_finrank_ker_eq (q := 4)
    (hH₂ := hH₂) (by norm_num) ENNReal.ofNat_ne_top hω hH hHs hJe hJper hJec hL hnd hregEnd hne hg
  have hbij := And.intro (LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1
    (Int.natCast_eq_zero.1 (hku.trans (by omega))))) hsu
  -- Glue the plane and the reflected trajectory, for the reversed data on the positive plane.
  have hg₀ : ω.IsConnectingTrajectory H Je B₀ x y.val g.val :=
    { hg with mem := hconfEnd x y.val hne (by omega) _ hg }
  have hv := hg₀.comp_neg hH
  have hns := hv.exists_apply_ne_apply_zero fun h ↦ hne <| Subtype.ext <| funext fun t ↦ by
    simpa using (congrFun h (-t)).symm
  have hu₀ : ω.IsFloerPlane (negative.perturbation H) J B₀ (fun t ↦ y.val.val (-t)) u :=
    { hu with mem := hconf y.val (by omega) _ hu }
  rw [perturbation_negative] at hu₀ hbij
  have key := exists_isOpenEmbedding_floerPlaneSpace (p := 4) (H := fun t x ↦ -H (-t) x)
    (Je := fun t ↦ Je (-t)) (u := u) (v := g.val.comp (-ContinuousMap.id (ℝ × ℝ)))
    (by norm_num) ENNReal.ofNat_ne_top hH' hHs' hJ
    (fun ζ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hB
    (fun z v _ ↦ (hJc z v).tames) hL' hnd' hB₀ hB₀B hu₀ hv hns hbij hsg
    (Int.natCast_inj.1 (hkg.trans (by omega)))
  rw [← perturbation_negative H] at key
  obtain ⟨R₀, G, hG, hGu, hGv, -, hnear⟩ := key
  exact ⟨R₀, G, hG, map_atTop_eq_planeBreakingFilter_mk (u := ⟨u, hmem⟩) hGu hGv hnear⟩

/-- **The compactified space of planes of index one is a compact one-manifold with boundary.** Under
the assumptions of
`TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_planeBreakingFilter`, let `x` be an
orbit in `B` with `deg x + 1 = dim_ℂ F`. Then the space of negative PSS planes and once-broken
planes in `B` with output `x` is a compact Hausdorff space with an atlas modelled on the half-line,
whose boundary points are exactly the once-broken planes. The atlas is topological: no compatibility
of its charts is claimed. -/
theorem exists_chartedSpace_compactifiedPlaneSpace_boundary_eq {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hH₂ x + 1 = Module.finrank ℂ F) :
    CompactSpace (ω.CompactifiedPlaneSpace (negative.perturbation H) J Je x) ∧
    T2Space (ω.CompactifiedPlaneSpace (negative.perturbation H) J Je x) ∧
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1)
        (ω.CompactifiedPlaneSpace (negative.perturbation H) J Je x),
      (𝓡∂ 1).boundary (ω.CompactifiedPlaneSpace (negative.perturbation H) J Je x) =
        range AdjoinPoints.point := by
  have hKH := perturbation_negative_eq_smul_of_le (T₀ := T₀) H
  have hJeqm (ζ : ℝ × ℝ) (hζ : ζ.1 ≤ -max T₀ 2) := hJeq ζ (hζ.trans (neg_le_neg (le_max_left _ _)))
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (n := ⊤) (p := negative) hH hHs τ
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  have hT := t2Space_compactifiedPlaneSpace (x := x) hKH hH hB hJt hJeqm (hK 1) (hK Complex.I) hJ
  refine ⟨compactSpace_compactifiedPlaneSpace hω hKH hH hB hJeqm hL hnd (hK 1) (hK Complex.I) hJ
    hJc hreg hregEnd hx, hT, ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  obtain ⟨_⟩ := nonempty_chartedSpace_floerPlaneSpace (p := 4) (d := 1)
    (K := negative.perturbation H) (x := fun t ↦ x.val (-t)) (H := fun t x ↦ -H (-t) x)
    (Je := fun t ↦ Je (-t)) (by norm_num) ENNReal.ofNat_ne_top
    (eq_smul_endAngularForm_positive_of_negative hKH)
    (by simpa using negative.periodic_endSign_mul hH) hB hJt
    (fun ζ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeqm hζ) hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hH₂ hH hnd)
    (hK 1) (hK Complex.I) hJ (fun w hw ↦ ⟨B₀, hB₀, hB₀B, hconf x hx.ge w hw⟩) fun w hw ↦ by
      obtain ⟨hs, hf, hk⟩ := surjective_floerConformalW1pOperator_and_finrank_ker_eq (q := 4)
        (hHs := hH₂) (by norm_num) ENNReal.ofNat_ne_top hω hKH hH hB hJeqm hL hnd (hK 1)
        (hK Complex.I) hJ hJc hw (hreg _ _ hw)
      exact ⟨hs, hf, by omega⟩
  refine exists_chartedSpace_euclideanHalfSpace_one_boundary_eq
    (F := EuclideanSpace ℝ (Fin 1)) (by simp) ?_ ?_
  · rintro _ ⟨b, rfl⟩
    obtain ⟨R₀, g, hg, hgb⟩ := exists_isOpenEmbedding_map_atTop_eq_planeBreakingFilter hω hH hHs hB
      hJeq hL hnd hJ hJc hreg hregEnd hB₀ hB₀B hconf hconfEnd hx b
    obtain ⟨S, hS, e, he⟩ := AdjoinPoints.exists_homeomorph_Ico_of_map_atTop_eq
      (N := planeBreakingFilter) (fun _ ↦ interior_mem_planeBreakingFilter) hg.continuous
      hg.injective hgb
    exact ⟨S, hS, 1, one_pos, e, he⟩
  · rintro (m | b) hb
    · exact AdjoinPoints.exists_nhds_homeomorph_of_chartedSpace m
    · exact (hb ⟨b, rfl⟩).elim

/-- **Once-broken planes come in pairs.** Under the assumptions of
`TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_planeBreakingFilter`, if
`deg x + 1 = dim_ℂ F`, the number of once-broken negative PSS planes in `B` with output `x` is
even. -/
theorem even_natCard_brokenPlaneSpace {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hH₂ x + 1 = Module.finrank ℂ F) :
    Even (Nat.card (ω.BrokenPlaneSpace (negative.perturbation H) J Je x)) := by
  obtain ⟨_, _, _, hb⟩ := exists_chartedSpace_compactifiedPlaneSpace_boundary_eq hω hH hHs hB hJeq
    hL hnd hJ hJc hreg hregEnd hB₀ hB₀B hconf hconfEnd hx
  have heven := ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one
    (M := ω.CompactifiedPlaneSpace (negative.perturbation H) J Je x)
  rwa [hb, ← Nat.card_coe_set_eq, Nat.card_range_of_injective AdjoinPoints.point_injective] at heven

/-- **The mod-two unit chain is a cycle.** Let `H` be a smooth one-periodic Hamiltonian with
globally Lipschitz suspended vector field, and let `J(z, x)` be smooth almost complex structures,
compatible with `ω = Im ⟪·, ·⟫`, which on the part `s ≤ -T₀` of the end of the negative PSS plane
are `J_e(t, x)`. Let `B` be a compact set in which all one-periodic orbits of `H` are nondegenerate.
Suppose that the linearized operators on `W^{1,2}` of the negative PSS planes in `B`, and of the
nonstationary connecting trajectories in `B` of `(H, J_e)`, are onto. Suppose also that the planes
in `B` with an output of degree at least `dim_ℂ F - 1`, and the trajectories in `B` between
different orbits along which the degree increases by at most one, lie in a compact set `B₀` of which
`B` is a neighbourhood. Then the Floer differential of the chain that counts the negative PSS planes
in `B` modulo two vanishes. -/
theorem floerMatrix_mulVec_pssUnitChain_eq_zero [Fintype (ω.periodicOrbitsIn H B)] :
    ω.floerMatrix Je B hH₂ *ᵥ ω.pssUnitChain J B hH₂ = 0 := by
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (n := ⊤) (p := negative) hH hHs τ
  rw [pssUnitChain_eq_planeUnitChain hH (hHs.of_le (by simp)) hB (fun z x _ ↦ (hJc z x).tames) hJeq
    (hJ.of_le (by simp))]
  exact (floerMatrix_mulVec_planeUnitChain_eq_zero_iff hω
    (perturbation_negative_eq_smul_of_le (T₀ := T₀) H) hH hB
    (fun ζ hζ ↦ hJeq ζ (hζ.trans (neg_le_neg (le_max_left _ _)))) hL hnd (hK 1) (hK Complex.I) hJ
    hJc hreg hregEnd).2 fun x hx ↦ even_natCard_brokenPlaneSpace hω hH hHs hB hJeq hL hnd hJ hJc
      hreg hregEnd hB₀ hB₀B hconf hconfEnd hx

end TauCeti.SymplecticForm
