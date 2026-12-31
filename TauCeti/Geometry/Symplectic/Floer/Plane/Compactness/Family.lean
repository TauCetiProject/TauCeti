/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.ExtendedOperator
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Family
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Compactness of Floer planes for families of data with a fixed end

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the perturbation `K_p` and the almost
complex structures `J_p(z, x)` on a symplectic vector space depend smoothly on a parameter `p` in a
finite-dimensional space `P`, with the same cylindrical data on the end for all `p`. For `P = ℝ`
this is a homotopy between two choices of data for the planes counted by the unit of Hamiltonian
Floer homology. The solutions of the family are the pairs `(p, u)` of a parameter and a solution
`u` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`.

* **Compactness.** Solutions `u_n` at parameters `p_n` in a compact set, with values in a compact
  set, bounded energy and prescribed action at the end, have a subsequence along which `p_n`
  converges to some `p₀` and `u_n` converges in `C¹`, locally uniformly on `ℂ`, to a solution at
  `p₀`. As for fixed data, the only loss of compactness is breaking at the end, where the action of
  the limit may be smaller.
* **Breaking costs index.** Let the target be a complex inner product space `F` with
  `ω = Im ⟪·, ·⟫`, and let the family be regular: the extended operators
  (`TauCeti.SymplecticForm.floerPlaneExtendedOperator`) at all solutions over a compact set of
  parameters are onto, and so are the operators of the nonstationary connecting trajectories of the
  end data. If the solutions `u_n` have the same end orbit `x`, then the limit has an end orbit `y`
  with `y = x` or `CZ(y) + 1 ≤ CZ(x)`, and `0 ≤ dim_ℂ F + CZ(y) + dim P`, the index of the extended
  operator at the limit. If the solutions `u_n` have index zero, the end cannot break; this is the
  first step in the proof of their finiteness, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Family`.

The corresponding results for the pair of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family.Index`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes_family`: compactness up to breaking at
  the end, for data depending on a parameter.
* `exists_subseq_tendsto_floerPlanes_family_and_orbitConleyZehnderIndex_le`: limits of solutions of
  a regular family.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their index and their compactness up to breaking at the end.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on homotopies of Floer data.
-/

public section

open Filter Set Function Topology MeasureTheory
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Compactness

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
  {B : Set V} {O : Set P}

/-- **Compactness of Floer planes for a family of data, up to breaking at the end.** Let `O` be an
open set of parameters. For every `p ∈ O` let `K_p` be equal to `H(t) dt` beyond the height `T₀` of
the end, for a `1`-periodic Hamiltonian `H` independent of `p`, and let the structures `J_p(z, x)`,
beyond `T₀` and read in the end lift, be `J_e(t, x)`, independent of `p`. Let the perturbation and
`J_p(z, x)` be smooth in `(p, z, x)` on `O × ℂ × V`, with `J_p(z, x)` tamed by `ω`. Suppose that the
suspended Hamiltonian vector field of `H` is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit of `H` in the compact set `B` is nondegenerate.

Let `u_n` be Floer planes in `B` for the data at `p_n`, for parameters in a compact set `C ⊆ O`,
with energy at most `E`, `E ≥ 0`, whose actions along the end tend to `a`. Then along a subsequence
`p_n` converges to some `p₀ ∈ C` and `u_n` converges in `C¹`, locally uniformly on the plane, to a
Floer plane in `B` for the data at `p₀` with energy at most `E`, whose actions along the end tend to
some `b ∈ [a - E, a]`. -/
theorem exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes_family (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hJt : ∀ p ∈ O, ∀ z x, ω.Tames (J p z x)) {C : Set P} (hC : IsCompact C) (hCO : C ⊆ O)
    {E a : ℝ} (hE₀ : 0 ≤ E) {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPlanes (K (p n)) (J (p n)) H B E a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b ∈ Icc (a - E) a, ∃ p₀ ∈ C,
      Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧ ∃ v ∈ ω.floerPlanes (K p₀) (J p₀) H B E b,
        TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
        TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop := by
  have huE (n : ℕ) := lintegral_floerEnergyDensity_le_of_mem_floerPlanes (hu n)
  obtain ⟨φ, p₀, v, hφ, hp₀, hpφ, hv, hvB, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le_family
      (hO.prod isOpen_univ) hKs hKt hJ (fun q hq ↦ hJt q.1 hq.1 q.2) hB hC isOpen_univ
      (prod_mono hCO subset_rfl) hp (fun n ↦ (contDiff_one_of_mem_floerPlanes (hu n)).contDiffOn)
      (fun n z _ ↦ apply_mem_of_mem_floerPlanes (hu n) z)
      (fun n z _ ↦ isComplexLinearMap_of_mem_floerPlanes (hu n) z)
      fun D _ _ ↦ ⟨E, fun n ↦ (setLIntegral_le_lintegral _ _).trans (huE n)⟩
  -- The energy is lower semicontinuous.
  replace hvE := (hvE univ subset_rfl MeasurableSet.univ).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ by simpa using huE (φ n)))
  rw [setLIntegral_univ] at hvE
  rw [tendstoLocallyUniformlyOn_univ] at hconv hdconv
  obtain ⟨b, hb, hvb⟩ := exists_mem_floerPlanes_of_tendstoLocallyUniformly
    (K := fun c : O ↦ K c) (J := fun c ↦ J c) (fun c ↦ hKH c c.property) hH hB
    (fun t x _ ↦ ω.tames_endStructure_of_eq (fun z ↦ hJt p₀ (hCO hp₀) z x) (hJeq p₀ (hCO hp₀)) t)
    (fun c ↦ hJeq c c.property) hL hnd (fun c ↦ hKs.contDiff_slice c.property)
    (fun c ↦ hKt.contDiff_slice c.property) (fun c ↦ hJ.contDiff_slice c.property) hE₀
    (c := fun n ↦ ⟨p (φ n), hCO (hp _)⟩) (fun n ↦ hu (φ n)) (c₀ := ⟨p₀, hCO hp₀⟩)
    ((contDiffOn_univ.1 hv).of_le (by simp)) (fun z ↦ hvB (mem_univ z))
    (fun z ↦ hvfl z (mem_univ z)) hvE hconv hdconv
  exact ⟨φ, hφ, b, hb, p₀, hp₀, hpφ, v, hvb, hconv, hdconv⟩

end Compactness

section Index

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {O : Set P}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Breaking costs index, in families.** Let `F` be a finite-dimensional complex inner product
space with the symplectic form `ω = Im ⟪·, ·⟫`, and let `O` be an open set of parameters in a
finite-dimensional space `P`. For every `p ∈ O` let `K_p` be equal to `H(t) dt` beyond the height
`T₀` of the end, for a `1`-periodic Hamiltonian `H` independent of `p`, and let the structures
`J_p(z, x)`, beyond `T₀` and read in the end lift, be `J_e(t, x)`, independent of `p`. Let the
perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on `O × ℂ × F`, with `J_p(z, x)` compatible
with `ω`. Suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz, so that
its evolution is defined, and that every `1`-periodic orbit of `H` in the compact set `B` is
nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular: the extended operator
(`TauCeti.SymplecticForm.floerPlaneExtendedOperator`) at every Floer plane in `B` of energy at most
`E` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized operator of
every nonstationary connecting trajectory in `B` for `(H, J_e)` (`hregEnd`).

Let `w_n` be Floer planes in `B` for the data at parameters `p_n ∈ C`, of energy at most `E`, whose
loops along the end converge uniformly to the same orbit `x`. Then along a subsequence `p_n`
converges to some `p₀ ∈ C` and `w_n` converges in `C¹`, locally uniformly on the plane, to a Floer
plane `v` for the data at `p₀`, of energy at most `E`, with an end orbit `y`, where `y = x` or
`CZ(y) + 1 ≤ CZ(x)`, and `0 ≤ dim_ℂ F + CZ(y) + dim P`. The hypothesis `hHs` follows from the
smoothness of the perturbation if `O` is nonempty; it is there because the Conley–Zehnder indices in
the statement refer to it. -/
theorem exists_subseq_tendsto_floerPlanes_family_and_orbitConleyZehnderIndex_le
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x)) {C : Set P} (hC : IsCompact C) (hCO : C ⊆ O)
    {E : ℝ}
    (hreg : ∀ p ∈ C, ∀ b, ∀ u ∈ ω.floerPlanes (K p) (J p) H B E b,
      Surjective (ω.floerPlaneExtendedOperator K J p u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPlanes (K (p n)) (J (p n)) H B E (ω.hamiltonianAction H x))
    (hwx : ∀ n, TendstoUniformly
      (fun s t ↦ (w n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop) :
    ∃ (φ : ℕ → ℕ) (p₀ : P) (v : ℝ × ℝ → F) (y : ℝ → F)
        (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t), StrictMono φ ∧
      p₀ ∈ C ∧ Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      v ∈ ω.floerPlanes (K p₀) (J p₀) H B E (ω.hamiltonianAction H y) ∧
      TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop ∧
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
      (y = x ∨
        ω.orbitConleyZehnderIndex hHs
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 ≤
        ω.orbitConleyZehnderIndex hHs
          (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)) ∧
      0 ≤ Module.finrank ℂ F + ω.orbitConleyZehnderIndex hHs
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + Module.finrank ℝ P := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨φ, hφ, b, -, p₀, hp₀, hpp₀, v, hv, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes_family hO hKH hH hB hJeq hL hnd hKs
      hKt hJ (fun p hp z x ↦ (hJc p hp z x).tames) hC hCO (le_max_right E 0) hp
      fun n ↦ floerPlanes_max_zero.superset (hw n)
  rw [floerPlanes_max_zero] at hv
  have hO₀ := hCO hp₀
  have hKs₀ := hKs.contDiff_slice hO₀
  have hKt₀ := hKt.contDiff_slice hO₀
  have hJ₀ := hJ.contDiff_slice hO₀
  have hJec (t : ℝ) (x : F) := compatible_endStructure_of_eq (hJc p₀ hO₀ · x) (hJeq p₀ hO₀) t
  have hJet (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je t x) := (hJec t x).tames
  obtain ⟨y, -, hy, -, rfl, κ, hκ, A, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes (hKH p₀ hO₀) hH hB
      hJet (hJeq p₀ hO₀) hL hnd hKs₀ hKt₀ hJ₀ hv
  have hvy : TendstoUniformly
      (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop :=
    tendstoUniformly_of_eventually_norm_sub_le (Real.tendsto_const_mul_exp_neg_mul_atTop A hκ)
      (hexp.mono fun s hs t ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
  obtain ⟨hHs₃, hJe, hJeper⟩ := contDiff_and_periodic_endData (hKH p₀ hO₀) hH (hJeq p₀ hO₀)
    (hKs₀.of_le (hle (n := 3))) (hKt₀.of_le (hle (n := 3))) (hJ₀.of_le (hle (n := 2)))
  refine ⟨φ, p₀, v, y, hy, hφ, hp₀, hpp₀, hv, hvy, hconv, hdconv,
    eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHs₃ hH hJe hJeper
      hB.isClosed hJec hL hnd hregEnd hx hy
      (reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes (K := fun c : O ↦ K c)
        (J := fun c ↦ J c) (fun c ↦ hKH c c.property) hH hB hJet (fun c ↦ hJeq c c.property) hL hnd
        (fun c ↦ hKs.contDiff_slice c.property) (fun c ↦ hKt.contDiff_slice c.property)
        (fun c ↦ hJ.contDiff_slice c.property) (c := fun n ↦ ⟨p (φ n), hCO (hp _)⟩)
        (fun n ↦ hw (φ n)) (c₀ := ⟨p₀, hO₀⟩) hv hconv hdconv (fun n ↦ hwx (φ n)) hvy), ?_⟩
  -- The limit is regular, so the index of its extended operator is nonnegative.
  obtain ⟨-, hind⟩ := isFredholm_floerPlaneExtendedOperator_and_index_eq hω (hKH p₀ hO₀) hH hHs hB
    (hJeq p₀ hO₀) hL hnd (hKs₀.of_le (hle (n := 4))) (hKt₀.of_le (hle (n := 4)))
    (hJ₀.of_le (hle (n := 3))) (hJc p₀ hO₀) hv
    (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) hvy.tendsto_at
  rw [ContinuousLinearMap.index_of_surjective _ (hreg p₀ hp₀ _ v hv), Int.cast_natCast] at hind
  exact hind ▸ Nat.cast_nonneg _

end Index

end TauCeti.SymplecticForm
