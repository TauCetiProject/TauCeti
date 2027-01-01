/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Subsequence
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Compactness of continuation cylinders in a symplectic vector space

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `K_s ds + K_t dt` be a smooth
Hamiltonian perturbation and `J(z, x)` a smooth family of almost complex structures on the cylinder
`ℝ × S¹`, that is, on `ℝ × ℝ` and of period one in `t`. The maps `u : ℝ × ℝ → V` of period one in
`t` that solve the Floer equation `(du - X_K)^{0,1} = 0`, with values in a fixed set `B` and energy
at most `E` over the fundamental strip `ℝ × [0, 1]`, form the set
`TauCeti.SymplecticForm.floerCylinderSet`. Its main examples are continuation cylinders between two
Hamiltonians, whose data are cylindrical outside a compact part of the cylinder
(`TauCeti.Floer.isCylindricalNearEnds_continuationHomotopy`). If `K_s = 0` and `J` is tamed by `ω`
on `B`, a solution of energy zero is stationary, `u(s, t) = u(0, t)`, also when `K_t` depends on `s`
(`TauCeti.SymplecticForm.apply_eq_apply_zero_of_mem_floerCylinderSet_zero`). The translates in `s`
of solutions are solutions for the translated data
(`TauCeti.SymplecticForm.comp_add_right_mem_floerCylinderSet`). The translate of a solution by `a`
solves the Floer equations of the ends beyond `a ± R`, if the data are cylindrical outside
`[-R, R] × ℝ`
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_sub_of_mem_floerCylinderSet`).

Let `B` be compact, with `J` tamed by `ω` on `B`. A symplectic vector space contains no holomorphic
spheres, so the energy of these solutions does not concentrate at a point. This file draws two
conclusions.

* If the data are cylindrical near the ends, the derivatives of the solutions are bounded on the
  whole cylinder by one constant
  (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_mem_floerCylinderSet`). On a compact
  part this is the bound for one window; at the ends the data do not depend on `s`, and one window
  serves for all its translates. So translates of solutions that converge pointwise converge
  locally uniformly
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_comp_sub_of_mem_floerCylinderSet`), and their
  derivatives converge too, for the solutions themselves
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_of_mem_floerCylinderSet`) and for their
  translates by amounts tending to `∞`
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_comp_sub_of_mem_floerCylinderSet`).
* Every sequence of these solutions has a subsequence that converges in `C¹` on compact sets to an
  element of the same set
  (`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_floerCylinderSet`). The limit is
  given by the Arzelà–Ascoli theorem, is smooth by elliptic regularity and has energy at most `E`
  by Fatou's lemma. It may run between other orbits than the members of the sequence, when Floer
  cylinders break off at the ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness and on continuation cylinders.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Theorem 4.1.1 and Appendix B.4.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

open Floer

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smooth maps `u : ℝ × ℝ → V` of period one in `t`, with values in `B`, that solve the Floer
equation `(du - X_K)^{0,1} = 0` for the perturbation `K = K_s ds + K_t dt` and the almost complex
structures `J(z, u z)`, and have Floer energy at most `E` over the strip `ℝ × [0, 1]`. -/
def floerCylinderSet (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (B : Set V) (E : ℝ) : Set (ℝ × ℝ → V) :=
  {u | ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ s t, u (s, t + 1) = u (s, t)) ∧ (∀ z, u z ∈ B) ∧
    (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E}

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V} {E : ℝ} {u : ℝ × ℝ → V}

/-- Membership in the set of Floer cylinders with values in `B` and energy at most `E`. -/
theorem mem_floerCylinderSet :
    u ∈ ω.floerCylinderSet J Ks Kt B E ↔
      ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ s t, u (s, t + 1) = u (s, t)) ∧ (∀ z, u z ∈ B) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
        ENNReal.ofReal E :=
  .rfl

/-- An element of the set of Floer cylinders of bounded energy is `C^n` for every `n ≤ ∞`. -/
theorem contDiff_of_mem_floerCylinderSet {n : ℕ∞} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ContDiff ℝ n u :=
  (mem_floerCylinderSet.1 hu).1.of_le (WithTop.coe_le_coe.2 le_top)

/-- An element of the set of Floer cylinders has period one in `t`. -/
theorem periodic_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (s t : ℝ) :
    u (s, t + 1) = u (s, t) :=
  (mem_floerCylinderSet.1 hu).2.1 s t

/-- An element of the set of Floer cylinders with values in `B` takes its values in `B`. -/
theorem mem_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (z : ℝ × ℝ) :
    u z ∈ B :=
  (mem_floerCylinderSet.1 hu).2.2.1 z

/-- An element of the set of Floer cylinders solves the Floer equation
`(du - X_K)^{0,1} = 0` for the almost complex structures `J(z, u z)`. -/
theorem isComplexLinearMap_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V) :=
  (mem_floerCylinderSet.1 hu).2.2.2.1 z

/-- An element `u` of the set of Floer cylinders solves the Floer equation in coordinates,
`∂_s u - X_{K_s}(u) + J (∂_t u - X_{K_t}(u)) = 0`. -/
theorem floer_eq_zero_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (z : ℝ × ℝ) :
    fderiv ℝ u z stdComplexLineReal - ω.hamiltonianVectorField (Ks z) (u z) +
      J z (u z) (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) = 0 :=
  (ω.isComplexLinearMap_perturbedFDeriv_iff _ _ _ u z).1
    (isComplexLinearMap_of_mem_floerCylinderSet hu z)

/-- **The Floer equations of a translated Floer cylinder.** If the data are cylindrical outside
`[-R, R] × ℝ`, the translate by `a` of a Floer cylinder solves the Floer equation of the negative
end for `s ≤ a - R` and that of the positive end for `s ≥ a + R`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_sub_of_mem_floerCylinderSet
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (a : ℝ) :
    (∀ z : ℝ × ℝ, z.1 ≤ a - R → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jm z.2 (u (z - (a, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (fun z ↦ u (z - (a, 0))) z :
        ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∀ z : ℝ × ℝ, a + R ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jp z.2 (u (z - (a, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (fun z ↦ u (z - (a, 0))) z :
        ℝ × ℝ →ₗ[ℝ] V) := by
  have hF := isComplexLinearMap_of_mem_floerCylinderSet hu
  have hadd (z : ℝ × ℝ) : z - (a, 0) = z + (-a, 0) := by simp [sub_eq_add_neg]
  simp only [hadd]
  exact ⟨fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg _
        (by simp only [Prod.fst_add]; linarith)).2 (hF _)),
    fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le _
        (by simp only [Prod.fst_add]; linarith)).2 (hF _))⟩

/-- An element of the set of Floer cylinders of energy at most `E` has energy at most `E` over the
strip `ℝ × [0, 1]`. -/
theorem setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E :=
  (mem_floerCylinderSet.1 hu).2.2.2.2

/-- The set of Floer cylinders is monotone in the target set `B` and the energy bound `E`. -/
theorem floerCylinderSet_mono {B' : Set V} {E' : ℝ} (hB : B ⊆ B') (hE : E ≤ E') :
    ω.floerCylinderSet J Ks Kt B E ⊆ ω.floerCylinderSet J Ks Kt B' E' :=
  fun _ hu ↦ mem_floerCylinderSet.2 ⟨contDiff_of_mem_floerCylinderSet hu,
    periodic_of_mem_floerCylinderSet hu, fun z ↦ hB (mem_of_mem_floerCylinderSet hu z),
    isComplexLinearMap_of_mem_floerCylinderSet hu,
    (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu).trans
      (ENNReal.ofReal_le_ofReal hE)⟩

/-- **Translates of Floer cylinders.** If `u` is a Floer cylinder for `(J, K_s, K_t)` with values in
`B` and energy at most `E`, its translate `(s, t) ↦ u (s + a, t)` is one for the translated data. -/
theorem comp_add_right_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (a : ℝ) :
    (fun z ↦ u (z + (a, 0))) ∈ ω.floerCylinderSet (fun z ↦ J (z + (a, 0)))
      (fun z ↦ Ks (z + (a, 0))) (fun z ↦ Kt (z + (a, 0))) B E := by
  obtain ⟨hs, hper, hB, hF, hE⟩ := mem_floerCylinderSet.1 hu
  refine mem_floerCylinderSet.2 ⟨hs.comp (by fun_prop), fun s t ↦ by simpa using hper (s + a) t,
    fun z ↦ hB _, fun z ↦ ?_, ?_⟩
  · rw [ω.perturbedFDeriv_comp_add_right]
    exact hF _
  · have hpre : (· + ((a, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc 0 1 := by ext; simp
    have h := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right Ks Kt u (a, 0)
      (univ ×ˢ Icc 0 1)
    simp only [floerEnergyDensity_constSmooth, hpre] at h
    exact h.trans_le hE

/-- **Floer cylinders of zero energy are stationary.** Let `K_{(s, t)}` be a `C¹` family of
Hamiltonians, which may depend on `s`, and let `J` be tamed by `ω` on `B`. A Floer cylinder `u` in
`B` for the data `(J, 0, K)` with energy at most zero satisfies `u(s, t) = u(0, t)`. -/
theorem apply_eq_apply_zero_of_mem_floerCylinderSet_zero (hKt : ContDiff ℝ 1 (uncurry Kt))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (hu : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) Kt B 0)
    (s t : ℝ) : u (s, t) = u (0, t) :=
  ω.apply_eq_apply_zero_of_lintegral_floerEnergyDensity_eq_zero hKt isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 1) hu).contDiffOn (subset_univ _)
    (fun z _ ↦ hJt z _ (mem_of_mem_floerCylinderSet hu z))
    (fun z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet hu z)
    (periodic_of_mem_floerCylinderSet hu)
    (le_antisymm ((setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu).trans_eq
      ENNReal.ofReal_zero) zero_le) s t

/-- **The energy over several periods.** Let `K_s` and `K_t` have period one in `t`, and let `u`
have period one in `t` over `S × ℝ`, for an open set `S`. If the energy of `u` over `S × [0, 1]` is
at most `E`, then its energy over `S × T`, where `T` lies in `k` consecutive periods `[n, n + k)`,
is at most `k E`. -/
theorem setLIntegral_floerEnergyDensity_le_natCast_mul_of_periodicOn
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {S : Set ℝ} (hS : IsOpen S) (hu : ∀ s ∈ S, ∀ t, u (s, t + 1) = u (s, t))
    (hE : ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
      ENNReal.ofReal E) {T : Set ℝ} {n : ℤ} {k : ℕ} (hT : T ⊆ Ico (n : ℝ) (n + k)) :
    ∫⁻ z in S ×ˢ T, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
      ENNReal.ofReal (k * E) := by
  classical
  have ho : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  -- Extended by a constant, the map is periodic on the plane.
  set v : ℝ × ℝ → V := (S ×ˢ (univ : Set ℝ)).piecewise u 0
  have hv (z : ℝ × ℝ) (hz : z ∈ S ×ˢ (univ : Set ℝ)) : v =ᶠ[𝓝 z] u :=
    eventuallyEq_of_mem (ho.mem_nhds hz) fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hvper : Periodic v ((0 : ℝ), (1 : ℝ)) := by
    rintro ⟨s, t⟩
    by_cases hs : s ∈ S
    · simpa [v, piecewise, hs] using hu s hs t
    · simp [v, hs]
  have hg : Periodic (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z))
      ((0 : ℝ), (1 : ℝ)) := fun z ↦ congrArg ENNReal.ofReal
    (ω.periodic_floerEnergyDensity (fun ⟨s, t⟩ ↦ by simpa using hKs s t)
      (fun ⟨s, t⟩ ↦ by simpa using hKt s t) hvper z)
  have heq (T : Set ℝ) (hT : MeasurableSet T) :
      ∫⁻ z in S ×ˢ T, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) =
        ∫⁻ z in S ×ˢ T, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) :=
    setLIntegral_congr_fun (hS.measurableSet.prod hT) fun z hz ↦ by
      rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hv z ⟨hz.1, mem_univ _⟩)]
  refine (lintegral_mono_set (prod_mono subset_rfl hT)).trans ?_
  rw [heq _ measurableSet_Ico, ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast]
  refine (hg.setLIntegral_prod_le_natCast_mul_of_subset_Ico hS.measurableSet subset_rfl).trans ?_
  rw [← heq _ measurableSet_Icc]
  gcongr

/-- For data of period one in `t`, the energy of a Floer cylinder of energy at most `E` over a set
`S × T`, where `T` lies in `k` consecutive periods `[n, n + k)`, is at most `k E`. -/
theorem setLIntegral_floerEnergyDensity_le_natCast_mul_of_mem_floerCylinderSet
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {S T : Set ℝ} {n : ℤ} {k : ℕ}
    (hT : T ⊆ Ico (n : ℝ) (n + k)) :
    ∫⁻ z in S ×ˢ T, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
      ENNReal.ofReal (k * E) :=
  (lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)).trans
    (setLIntegral_floerEnergyDensity_le_natCast_mul_of_periodicOn hKs hKt isOpen_univ
      (fun s _ t ↦ periodic_of_mem_floerCylinderSet hu s t)
      (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu) hT)

/-- The energy of a Floer cylinder of energy at most `E` over a set `S × (-1, 2)`, which lies in
three periods, is at most `3 E`. -/
private theorem setLIntegral_floerEnergyDensity_le_three_mul
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (S : Set ℝ) :
    ∫⁻ z in S ×ˢ Ioo (-1) 2, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
      ENNReal.ofReal (3 * E) := by
  simpa using setLIntegral_floerEnergyDensity_le_natCast_mul_of_mem_floerCylinderSet hKs hKt hu
    (S := S) (n := -1) (k := 3) fun t ht ↦ ⟨by simpa using ht.1.le, by norm_num; exact ht.2⟩

end NormedSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V} {E : ℝ}

/-- **The derivative bound on a compact set.** For `C²` data of period one in `t`, tamed on `B`,
the derivatives of the Floer cylinders with values in `B` and energy at most `E` are bounded on
every compact set by one constant. -/
private theorem exists_forall_norm_fderiv_le_of_isCompact
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (E : ℝ) {C : Set (ℝ × ℝ)}
    (hC : IsCompact C) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ z ∈ C, ‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      (U := Ioo (-(r + 1)) (r + 1) ×ˢ Ioo (-1) 2) (D := Icc (-r) r ×ˢ Icc 0 1)
      (isOpen_Ioo.prod isOpen_Ioo) (isCompact_Icc.prod isCompact_Icc)
      (prod_mono (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hB hKs.contDiffOn hKt.contDiffOn
      hJ.contDiffOn (fun z _ x hx ↦ hJt z x hx) (3 * E)
  refine ⟨M, fun u hu ⟨s, t⟩ hz ↦ ?_⟩
  have hs : |s| ≤ r := (norm_fst_le (s, t)).trans (mem_closedBall_zero_iff.1 (hr hz))
  have hper : Periodic (fun t ↦ fderiv ℝ u (s, t)) 1 :=
    fun t ↦ fderiv_add_snd_of_periodic_snd (periodic_of_mem_floerCylinderSet hu) s t
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [heq]
  exact hM (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun z _ ↦ mem_of_mem_floerCylinderSet hu z)
    (fun z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet hu z)
    (setLIntegral_floerEnergyDensity_le_three_mul hKsper hKtper hu (Ioo _ _))
    (s, t') ⟨abs_le.1 hs, Ico_subset_Icc_self ht'⟩

/-- **The derivative bound where the data do not depend on `s`.** For data `(Jₑ_t, 0, Hₑ_t)` there
is one constant that bounds the derivatives on `{s₀} × [0, 1]` of all Floer cylinders with values
in `B` and energy at most `E`, for all data that agree with `(Jₑ_t, 0, Hₑ_t)` for `|s - s₀| < 1`:
the bound of one window, translated by `s₀`. -/
private theorem exists_forall_norm_fderiv_le_of_eq_cylindrical {He : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} (hHe : ContDiff ℝ 2 (uncurry He))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (E : ℝ) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ s₀ : ℝ,
      (∀ z : ℝ × ℝ, z.1 ∈ Ioo (s₀ - 1) (s₀ + 1) →
        J z = Je z.2 ∧ Ks z = (fun _ ↦ 0) ∧ Kt z = He z.2) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (s₀, t)‖ ≤ M := by
  have hUo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ He w.2) (J := fun w ↦ Je w.2)
      (D := {0} ×ˢ Icc 0 1) hUo (isCompact_singleton.prod isCompact_Icc)
      (prod_mono (by simp) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hB
      contDiffOn_const (contDiff_uncurry_cylindrical hHe).contDiffOn
      (hJe.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      (fun z _ x hx ↦ hJt z.2 x hx) (3 * E)
  refine ⟨M, fun u hu s₀ hdata t ht ↦ ?_⟩
  have hd (z : ℝ × ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) :=
    hdata (z + (s₀, 0)) (by
      simp only [Prod.fst_add, mem_Ioo]
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
  -- On the window, the translate `w = u(· + (s₀, 0))` has the perturbed derivative of `u`.
  set w : ℝ × ℝ → V := fun z ↦ u (z + (s₀, 0))
  have hw (z : ℝ × ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) :
      ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ He w.2) w z =
        ω.perturbedFDeriv Ks Kt u (z + (s₀, 0)) := by
    rw [← ω.perturbedFDeriv_comp_add_right]
    exact ω.perturbedFDeriv_congr _ (hd z hz).2.1.symm (by simpa using (hd z hz).2.2.symm)
  have hpre : (· + (s₀, (0 : ℝ))) ⁻¹' (Ioo (s₀ - 1) (s₀ + 1) ×ˢ Ioo (-1) 2) =
      Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add, add_zero]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
  have hE : ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ He w.2) w z) ≤ ENNReal.ofReal (3 * E) := by
    refine le_of_eq_of_le ?_
      (setLIntegral_floerEnergyDensity_le_three_mul hKs hKt hu (Ioo (s₀ - 1) (s₀ + 1)))
    have htr := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right Ks Kt u (s₀, 0)
      (Ioo (s₀ - 1) (s₀ + 1) ×ˢ Ioo (-1) 2)
    rw [hpre] at htr
    simp only [floerEnergyDensity_constSmooth] at htr
    rw [← htr]
    exact setLIntegral_congr_fun hUo.measurableSet fun z hz ↦ by
      rw [ω.floerEnergyDensity_comp_add_right, floerEnergyDensity_def, floerEnergyDensity_def,
        hw z hz]
  have h := hM (u := w)
    (((contDiff_of_mem_floerCylinderSet hu).comp (contDiff_id.add contDiff_const)).contDiffOn)
    (fun z _ ↦ mem_of_mem_floerCylinderSet hu _) (fun z hz ↦ by
      have hF := isComplexLinearMap_of_mem_floerCylinderSet hu (z + (s₀, 0))
      rw [(hd z hz).1, Prod.snd_add, add_zero] at hF
      rwa [hw z hz]) hE (0, t) ⟨rfl, ht⟩
  simpa [w, fderiv_comp_add_right] using h

/-- **Continuation cylinders of bounded energy in a symplectic vector space have bounded
derivatives.** Let the perturbation `K_s ds + K_t dt` and the almost complex structures `J(z, x)`
be `C²`, of period one in `t` and cylindrical near the ends, and let `B ⊆ V` be compact with
`J(z, x)` tamed by `ω` for `x ∈ B`. For every `E` there is a bound `M` such that every Floer
cylinder `u` with values in `B` and energy at most `E` satisfies `‖du‖ ≤ M` everywhere. -/
theorem exists_forall_norm_fderiv_le_of_mem_floerCylinderSet
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
    {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (E : ℝ) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ z, ‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hKt
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hKt
  -- The bounds beyond `±(R + 1)` and on the core `[-(R + 1), R + 1] × [0, 1]`.
  obtain ⟨Mm, hMm⟩ := exists_forall_norm_fderiv_le_of_eq_cylindrical (J := J) hHm hJm hB
    (hcyl.tames_almostComplex_neg hJt) hKsper hKtper E
  obtain ⟨Mp, hMp⟩ := exists_forall_norm_fderiv_le_of_eq_cylindrical (J := J) hHp hJp hB
    (hcyl.tames_almostComplex_pos hJt) hKsper hKtper E
  obtain ⟨Mc, hMc⟩ := exists_forall_norm_fderiv_le_of_isCompact hKs hKt hJ hKsper hKtper hB hJt E
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  refine ⟨max Mc (max Mm Mp), fun u hu ⟨s, t⟩ ↦ ?_⟩
  -- Reduce to `t ∈ [0, 1)` by periodicity.
  have hper : Periodic (fun t ↦ fderiv ℝ u (s, t)) 1 :=
    fun t ↦ fderiv_add_snd_of_periodic_snd (periodic_of_mem_floerCylinderSet hu) s t
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [heq]
  have ht₀ := Ico_subset_Icc_self ht'
  rcases lt_or_ge s (-(R + 1)) with hs | hs
  · refine (hMm u hu s (fun z hz ↦ ?_) t' ht₀).trans (le_max_of_le_right (le_max_left _ _))
    have hz' : z.1 ≤ -R := by linarith [hz.2]
    exact ⟨hcyl.almostComplex_eq_of_le_neg z hz',
      hcyl.hamiltonianS_eq_zero z fun h ↦ h.1.not_ge hz', hcyl.hamiltonianT_eq_of_le_neg z hz'⟩
  rcases lt_or_ge (R + 1) s with hs' | hs'
  · refine (hMp u hu s (fun z hz ↦ ?_) t' ht₀).trans (le_max_of_le_right (le_max_right _ _))
    have hz' : R ≤ z.1 := by linarith [hz.1]
    exact ⟨hcyl.almostComplex_eq_of_le z hz',
      hcyl.hamiltonianS_eq_zero z fun h ↦ h.2.not_ge hz', hcyl.hamiltonianT_eq_of_le z hz'⟩
  · exact (hMc u hu (s, t') ⟨⟨hs, hs'⟩, ht₀⟩).trans (le_max_left _ _)

section Convergence

variable {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
  {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
  (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hKs hKt hJ hKsper hKtper hB hJt

/-- **Translates of Floer cylinders that converge pointwise converge locally uniformly.** Let `w k`
be Floer cylinders with values in the compact set `B` and energy at most `E`, for data as in
`exists_forall_norm_fderiv_le_of_mem_floerCylinderSet`. If their translates by some `a k` converge
pointwise, they do so locally uniformly. -/
theorem tendstoLocallyUniformly_comp_sub_of_mem_floerCylinderSet
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {a : ι → ℝ × ℝ} {f : ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : ∀ z, Tendsto (fun k ↦ w k (z - a k)) l (𝓝 (f z))) :
    TendstoLocallyUniformly (fun k z ↦ w k (z - a k)) f l := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt E
  have hd (k : ι) : Differentiable ℝ fun z ↦ w k (z - a k) :=
    ((contDiff_of_mem_floerCylinderSet (n := 1) (hw k)).differentiable one_ne_zero).comp
      (by fun_prop)
  have hequi := equicontinuousOn_of_forall_isCompact_norm_fderiv_le isOpen_univ
    (fun k ↦ (hd k).differentiableOn)
    fun _ _ _ ↦ ⟨M, fun k z _ ↦ by simpa only [fderiv_comp_sub] using hM _ (hw k) (z - a k)⟩
  exact tendstoLocallyUniformly_iff_forall_isCompact.2 fun C hC ↦
    (hequi.mono (subset_univ C)).tendstoUniformlyOn_of_tendsto hC fun z _ ↦ hlim z

/-- **Floer cylinders that converge pointwise converge in `C¹`.** Let `w k` be Floer cylinders with
values in the compact set `B` and energy at most `E`, for data as in
`exists_forall_norm_fderiv_le_of_mem_floerCylinderSet`. If `w k` tends to `v` pointwise, then the
derivatives converge to that of `v`, locally uniformly. -/
theorem tendstoLocallyUniformly_fderiv_of_mem_floerCylinderSet
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerCylinderSet J Ks Kt B E)
    (hwv : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (v z))) :
    TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt E
  exact tendstoLocallyUniformly_fderiv_of_eventually_floer hKs hKt (hJ.of_le one_le_two)
    (fun k ↦ contDiff_of_mem_floerCylinderSet (hw k)) (fun _ _ ↦ ⟨M, fun k z _ ↦ hM _ (hw k) z⟩)
    (fun _ ↦ ⟨univ, univ_mem, .of_forall fun k z _ ↦
      isComplexLinearMap_of_mem_floerCylinderSet (hw k) z⟩) hwv

/-- **Translates of Floer cylinders that converge pointwise converge in `C¹`.** Let `w k` be Floer
cylinders with values in the compact set `B` and energy at most `E`, for data as in
`exists_forall_norm_fderiv_le_of_mem_floerCylinderSet`, and let `a k → ∞`. If the translates
`w k (· - (a k, 0))` tend to `u` pointwise, then their derivatives converge to that of `u`, locally
uniformly. -/
theorem tendstoLocallyUniformly_fderiv_comp_sub_of_mem_floerCylinderSet
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {a : ι → ℝ}
    {u : ℝ × ℝ → V} (hw : ∀ k, w k ∈ ω.floerCylinderSet J Ks Kt B E) (ha : Tendsto a l atTop)
    (hwu : ∀ z, Tendsto (fun k ↦ w k (z - (a k, 0))) l (𝓝 (u z))) :
    TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (a k, 0))) (fderiv ℝ u) l := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hKt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt E
  have hd (k : ι) (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ w k (z - (a k, 0))) z =
      fderiv ℝ (w k) (z - (a k, 0)) := fderiv_comp_sub _
  simp only [← hd]
  refine tendstoLocallyUniformly_fderiv_of_eventually_floer (J := fun z ↦ Jm z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ Hm z.2) (ω := ω) contDiff_const
    (hHm.comp (by fun_prop : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)))
    ((hJm.of_le one_le_two).comp
      (by fun_prop : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)))
    (fun k ↦ (contDiff_of_mem_floerCylinderSet (hw k)).comp (by fun_prop))
    (fun _ _ ↦ ⟨M, fun k z _ ↦ (hd k z).symm ▸ hM _ (hw k) _⟩) (fun z₀ ↦ ?_) hwu
  -- On compact sets the translated cylinders eventually solve the equation of the negative end.
  exact ⟨{z | z.1 < z₀.1 + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds (by simp),
    (ha.eventually_ge_atTop (z₀.1 + 1 + R)).mono fun k hk z hz ↦
      (isComplexLinearMap_perturbedFDeriv_comp_sub_of_mem_floerCylinderSet hcyl (hw k)
        (a k)).1 z (by linarith [mem_ofPred_eq ▸ hz])⟩

end Convergence

/-- **Floer cylinders of bounded energy in a symplectic vector space are compact in `C¹_loc`.** Let
the perturbation `K_s ds + K_t dt` and the almost complex structures `J(z, x)` be smooth and of
period one in `t`, and let `B ⊆ V` be compact with `J(z, x)` tamed by `ω` for `x ∈ B`. Every
sequence of Floer cylinders with values in `B` and energy at most `E` has a subsequence that
converges, together with its derivatives and locally uniformly, to a Floer cylinder with values in
`B` and energy at most `E`. -/
theorem exists_subseq_tendstoLocallyUniformly_floerCylinderSet
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet J Ks Kt B E,
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop := by
  have htop : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  -- No energy concentrates, so the derivatives are bounded on compact sets, and a subsequence
  -- converges in `C¹` to a smooth solution `v` with values in `B`.
  obtain ⟨φ, v, hφ, hv, hvB, hvF, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le isOpen_univ hB
      hKs.contDiffOn hKt.contDiffOn hJ.contDiffOn
      (fun n ↦ (contDiff_of_mem_floerCylinderSet (hu n)).contDiffOn)
      (fun n z _ ↦ mem_of_mem_floerCylinderSet (hu n) z)
      (fun n z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet (hu n) z) fun C hC _ ↦
        (exists_forall_norm_fderiv_le_of_isCompact (hKs.of_le htop) (hKt.of_le htop)
          (hJ.of_le htop) hKsper hKtper hB hJt E hC).imp fun M hM n ↦ hM (u n) (hu n)
  have hpt (z : ℝ × ℝ) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
    hconv.tendsto_at (mem_univ z)
  refine ⟨φ, hφ, v, ⟨contDiffOn_univ.1 hv, fun s t ↦ ?_, fun z ↦ hvB (mem_univ z),
    fun z ↦ hvF z (mem_univ z), ?_⟩,
    tendstoLocallyUniformlyOn_univ.1 hconv, tendstoLocallyUniformlyOn_univ.1 hdconv⟩
  · exact tendsto_nhds_unique
      ((hpt (s, t + 1)).congr fun n ↦ periodic_of_mem_floerCylinderSet (hu (φ n)) s t) (hpt (s, t))
  · -- The energy is lower semicontinuous.
    exact (hvE _ (subset_univ _) (MeasurableSet.univ.prod measurableSet_Icc)).trans
      (liminf_le_of_frequently_le' (.of_forall fun n ↦
        setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet (hu (φ n))))

end InnerProductSpace

end TauCeti.SymplecticForm
