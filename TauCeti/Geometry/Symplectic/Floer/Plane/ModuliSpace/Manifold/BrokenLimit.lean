/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.SignedOrbit
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.BrokenLimit.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Structure
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Broken limits of Floer planes in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be smooth Floer
data on a PSS plane `p` with end sign `ε`, equal to `H(t) dt` and `J_e(t)` far out on the end, where
the one-periodic orbits of `H` are nondegenerate and `J` is tamed by `ω`. A sequence of Floer planes
with a fixed orbit, whose energies converge to `A`, has a subsequence that converges to a broken
configuration: a Floer plane and a chain of Floer trajectories along the end, off finitely many
bubbling points which carry positive masses, the energies lost there
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_levels_and_limit_of_forall_exp_le`).

This file extracts the part of that statement which index arguments use
(`TauCeti.SmoothTwoForm.exists_strictMono_levels_isFloerPlane`). The pieces of the limit are a Floer
plane of `p` and Floer trajectories of `ε H(ε t)` between contractible orbits. Their energies add up
to at most `A`, and if they add up to `A`, then no energy is lost, so there are no bubbling points
and the convergence is locally uniform everywhere. It is the counterpart for planes
of `TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants_family`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.7 and 12.1, on bubbling.
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

/-- **Positive masses vanish if no energy is lost.** Let the energies `V` of a limit on the plane
and `W i` of its levels, and the positive masses of the bubbles on the plane and on the levels, add
up to at most `A`. Then `V` and the `W i` add up to at most `A`, and if they add up to `A`, there
are no bubbles. -/
private theorem add_sum_le_and_eq_empty_of_pos {V A : ℝ} {k : ℕ} {Z : Finset (ℝ × ℝ)}
    {m : ℝ × ℝ → ℝ} {Z' : Fin k → Finset (ℝ × ℝ)} {μ : Fin k → ℝ × ℝ → ℝ} {W : Fin k → ℝ}
    (hm : ∀ z ∈ Z, 0 < m z) (hμ : ∀ i, ∀ z ∈ Z' i, 0 < μ i z)
    (h : V + ∑ z ∈ Z, m z + ∑ i, (W i + ∑ z ∈ Z' i, μ i z) ≤ A) :
    V + ∑ i, W i ≤ A ∧ (V + ∑ i, W i = A → Z = ∅ ∧ ∀ i, Z' i = ∅) := by
  obtain ⟨hZ₀, hZ⟩ := Fintype.sum_sum_nonneg_and_eq_empty_of_pos (ι := Unit) (Z := fun _ ↦ Z)
    (μ := fun _ ↦ m) fun _ ↦ hm
  obtain ⟨hZ₀', hZ'⟩ := Fintype.sum_sum_nonneg_and_eq_empty_of_pos hμ
  simp only [Fintype.sum_unique] at hZ₀ hZ
  rw [Finset.sum_add_distrib] at h
  exact ⟨by linarith, fun hA ↦ ⟨hZ (by linarith) (), hZ' (by linarith)⟩⟩

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {p : PSSPlane} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- If the one-periodic orbits of `H` are nondegenerate, then so are those of `ε H(ε t)`, for the
end sign `ε` of a PSS plane. -/
private theorem isNondegenerateFixedPt_endSign_mul_of_forall (hω : ω.IsNondegenerate)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (y 0)) {y : ℝ → M}
    (hy : y ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1) :
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 0 1) (y 0) := by
  have h := p.mem_periodicSolutions_comp_endSign_mul hy
  simp only [← mul_assoc, endSign_mul_endSign, one_mul] at h
  exact isNondegenerateFixedPt_sign_mul p.endSign_mul_endSign hω hH hHs h <| by
    simpa only [mul_zero] using hnd _ h

/-- **The pieces of a broken limit of Floer planes run between contractible orbits.** Let `v` be a
solution of finite energy on the plane, and let `w i` be Floer cylinders of `ε H(ε t)` of finite
energy which form a chain between orbits `γ j`, starting at the limit of `v` along the end and
ending at a contractible orbit. The limits are uniform when read through an embedding `e`. Then all
`γ j` are contractible, the `w i` are Floer trajectories, and `v` is a Floer plane, whose orbit is
read on the end of the positive plane as `γ 0`. -/
private theorem exists_orbits_of_chain (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    {F : Type*} [NormedAddCommGroup F] {e : M → F} (he : IsEmbedding e) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hvfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hvint : Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v))
    {m : ℕ} {γ : Fin (m + 1) → ℝ → M} {w : Fin m → ℝ × ℝ → M}
    (hvu : TendstoUniformly (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t))))
      (e ∘ γ 0) atTop)
    (hw : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (w i)) (hwper : ∀ i s t, w i (s, t + 1) = w i (s, t))
    (hwfl : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jₑ (p.endSign * z.2) (w i z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun z x ↦ p.endSign * H (p.endSign * z.2) x) (w i) z).toLinearMap)
    (hwint : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z x ↦ p.endSign * H (p.endSign * z.2) x) (w i)) (univ ×ˢ Ico 0 1))
    (hγ : ∀ j, γ j ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1)
    (hbot : ∀ i, TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot)
    (htop : ∀ i, TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop)
    (hlast : γ (Fin.last m) ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1) :
    ∃ (y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      (γ' : Fin (m + 1) → contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1),
      (∀ j, (γ' j).val = γ j) ∧ γ' 0 = signedOrbit ω H p.endSign_mul_endSign y ∧
      (∀ i, IsFloerTrajectory ω (fun t x ↦ p.endSign * H (p.endSign * t) x)
        (fun t ↦ Jₑ (p.endSign * t)) (γ' i.castSucc).val (γ' i.succ).val (w i)) ∧
      IsFloerPlane ω p K J y.val v := by
  obtain ⟨-, hJₑs, hJₑt, hJₑp⟩ :=
    hω.apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure hJ hJt hJe
  have hend {f : ℝ × ℝ → M} {l : Filter ℝ} {g : ℝ → M} (hg : g ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1)
      (h : TendstoUniformly (fun s t ↦ e (f (s, t))) (e ∘ g) l) (t : ℝ) :
      Tendsto f (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
    he.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h.tendstoLocallyUniformly
      (continuous_of_mem_periodicSolutions hg).continuousAt
  have htraj := IsFloerTrajectory.forall_of_chain hω
    (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (p.periodic_endSign_mul hH)
    hJₑs hJₑp hJₑt hw hwper hwfl hwint
    (fun i ↦ hend (hγ _) (hbot i)) (fun i ↦ hend (hγ _) (htop i)) hlast
  refine ⟨(signedOrbit ω H p.endSign_mul_endSign).symm ⟨γ 0, htraj.1 0⟩,
    fun j ↦ ⟨γ j, htraj.1 j⟩, fun _ ↦ rfl, (Equiv.apply_symm_apply _ _).symm, htraj.2, hv, hvfl,
    hvint, fun t ↦ ?_⟩
  -- The end loops of `v` are its readings on the end of the positive plane, at the time `ε t`.
  rw [signedOrbit_symm_apply]
  refine ((hend (f := fun z ↦ v (realChart positive.cylindricalEndLift z)) (hγ 0) hvu
    (p.endSign * t)).comp (tendsto_fst.prodMk
      ((tendsto_const_nhds.mul tendsto_id).comp tendsto_snd))).congr fun z ↦ ?_
  simp only [comp_apply, id_eq, endLoopMap_apply, p.realChart_positive_cylindricalEndLift_eq,
    ← mul_assoc, endSign_mul_endSign, one_mul]

/-- **Floer planes converge to a broken configuration, without spheres if no energy is lost.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`. Let `K` and `J` be smooth Floer data on
the PSS plane `p` with end sign `ε`, equal beyond the height `T₀` of its end to `H(t) dt`, for a
smooth one-periodic Hamiltonian `H` with nondegenerate one-periodic orbits, and to `J_e(t)`, with
`J` tamed by `ω`. Let `u_k` be Floer planes with the contractible orbit `x`, whose energies converge
to `A`. Then there are a subsequence `φ`, a Floer plane `v` with a contractible orbit `y`, and
heights `s i n → ∞` which drift apart and Floer trajectories `w i` of `ε H(ε t)` and `J_e(ε t)`
forming a chain from `y` to `x`, read on the end of the positive plane
(`TauCeti.SmoothTwoForm.signedOrbit`), such that

* `u_(φ n)` converges to `v` pointwise, off a finite set;
* the energies of `v` and of all the `w i` add up to at most `A`;
* if they add up to `A`, then `u_(φ n)` converges to `v` locally uniformly on the plane, and the
  translates of the end by `s i n` converge to `w i` locally uniformly on the whole plane.

If the energies add up to less than `A`, then spheres may bubble off. -/
theorem exists_strictMono_levels_isFloerPlane (hω : ω.IsNondegenerate)
    (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (y 0))
    {x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    {u : ℕ → ℝ × ℝ → M} {A : ℝ} (hu : ∀ k, IsFloerPlane ω p K J x.val (u k))
    (hA : Tendsto (fun k ↦ ∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) atTop (𝓝 A)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
        (v : ℝ × ℝ → M) (m : ℕ) (s : Fin m → ℕ → ℝ)
        (γ : Fin (m + 1) → contractiblePeriodicSolutions
          (fun t ↦ ω.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1)
        (w : Fin m → ℝ × ℝ → M),
        IsFloerPlane ω p K J y.val v ∧
        (∀ i, IsFloerTrajectory ω (fun t x ↦ p.endSign * H (p.endSign * t) x)
          (fun t ↦ Jₑ (p.endSign * t)) (γ i.castSucc).val (γ i.succ).val (w i)) ∧
        γ 0 = signedOrbit ω H p.endSign_mul_endSign y ∧
        γ (Fin.last m) = signedOrbit ω H p.endSign_mul_endSign x ∧
        (∀ i, Tendsto (s i) atTop atTop) ∧
        (∀ i j, i < j → Tendsto (fun n ↦ s j n - s i n) atTop atTop) ∧
        (∃ Z : Finset (ℝ × ℝ), ∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) +
          ∑ i, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun z x ↦ p.endSign * H (p.endSign * z.2) x) (w i) z ≤ A ∧
        ((∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) +
          ∑ i, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun z x ↦ p.endSign * H (p.endSign * z.2) x) (w i) z = A →
          (∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
          ∀ i z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
            u (φ r.1) (realChart positive.cylindricalEndLift (r.2 + (s i r.1, 0)))) (atTop ×ˢ 𝓝 z)
            (𝓝 (w i z))) := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hX (v : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (U := univ) (fun z _ x ↦ hK v (z, x)) α
  have hJ' := (hω.apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure hJ hJt hJe).1
  obtain ⟨B, hB⟩ := hA.bddAbove_range
  obtain ⟨φ, hφ, Z, v, μ, m, s, γ, Z', w, μ', hv, hconv, hvfl, hvint, hμ, -, htop, hs, hγm, hγ,
      hvu, hw, htot⟩ :=
    hω.exists_strictMono_levels_and_limit_of_forall_exp_le (T := max T₀ 2)
      (Jend := fun t ↦ Jₑ (p.endSign * t)) (le_max_right _ _)
      (fun w hw ↦ (p.eq_perturbation_of_exp_le_norm hKH le_rfl hw).trans
        (congrFun (p.perturbation_eq_positive H) w)) (p.periodic_endSign_mul hH)
      ((contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs).of_le (by simp))
      (fun α ↦ (hJ α).of_le (by simp)) (fun v α ↦ (hX v α).of_le (by simp)) hJt
      (fun s t y hs ↦ hJ' s t y ((le_max_left _ _).trans hs))
      (fun t ↦ by
        obtain ⟨J₀, h⟩ := exists_smoothAlmostComplexStructure_apply_eq hJ
          (realChart positive.cylindricalEndLift (T₀, t))
        exact ⟨J₀, fun x v ↦ hJ' T₀ t x le_rfl ▸ h x v⟩)
      (he.of_le (by simp)) hemb.injective (fun q ↦ injective_mvfderiv_iff.2 (hde q))
      (fun y hy ↦ isNondegenerateFixedPt_endSign_mul_of_forall hω hH hHs hnd hy)
      (fun k ↦ (hu k).contMDiff hω hK hJ) (fun k ↦ (hu k).isComplexLinearMap)
      (fun k ↦ (hu k).integrable) (fun k ↦ hB (mem_range_self k))
      (contractiblePeriodicSolutions_subset (signedOrbit ω H p.endSign_mul_endSign x).property)
      fun k ↦ (hemb.continuous.tendsto _).comp <| by
        simpa [comp_def, endLoopMap_apply, p.realChart_positive_cylindricalEndLift_eq] using
          ((hu k).tendsto 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : ℝ))))
  choose _ hw₃ hwper hwconv hwfl hwint hμ' _ hbot htop' using hw
  obtain ⟨y, γ', hγ', hy, hwF, hv'⟩ := exists_orbits_of_chain hω hH hHs hJ hJt hJe hemb.isEmbedding
    (hv.of_le (by norm_num)) hvfl hvint hvu (fun i ↦ (hw₃ i).of_le (by norm_num)) hwper hwfl hwint
    hγ hbot htop' (hγm ▸ (signedOrbit ω H p.endSign_mul_endSign x).property)
  -- The energies of the pieces and the masses add up to at most `A`.
  obtain ⟨hle, hempty⟩ := add_sum_le_and_eq_empty_of_pos hμ hμ' <| le_of_forall_lt_imp_le_of_dense
    fun a ha ↦ ge_of_tendsto (hA.comp hφ.tendsto_atTop) ((htot a ha).mono fun _ h ↦ h.le)
  refine ⟨φ, hφ, y, v, m, s, γ', w, hv', hwF, hy, Subtype.ext ((hγ' _).trans hγm), htop, hs,
    ⟨Z, fun z hz ↦ hemb.isEmbedding.tendsto_nhds_iff.2 (hconv.tendsto_at hz)⟩, hle,
    fun h ↦ ⟨fun z ↦ ?_, fun i z ↦ ?_⟩⟩
  · rw [(hempty h).1, Finset.coe_empty, compl_empty, tendstoLocallyUniformlyOn_univ] at hconv
    exact hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly hconv
      hv.continuous.continuousAt
  · have h' := hwconv i
    simp only [(hempty h).2 i, Finset.notMem_empty, not_false_eq_true, ofPred_true,
      tendstoLocallyUniformlyOn_univ] at h'
    exact hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h'
      (hw₃ i).continuous.continuousAt

end TauCeti.SmoothTwoForm
