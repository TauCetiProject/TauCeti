/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# Compactness of Floer pairs of pants for families of data with fixed ends

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the perturbation
`K_p` and the almost complex structures `J_p(z, x)` on a symplectic vector space depend smoothly on
a parameter `p` in a finite-dimensional space, with the same cylindrical data on the ends for all
`p`. This is the situation of a homotopy between two choices of data for the pair-of-pants product.
This file proves that solutions `u_n` at parameters `p_n` in a compact set, with values in a compact
set, bounded energy and prescribed actions at the ends, have a subsequence along which `p_n`
converges to some `p₀` and `u_n` converges in `C¹`, locally uniformly on `S`, to a solution at `p₀`.
As for fixed data, the only loss of compactness is breaking at the ends, where the actions of the
limit may be smaller.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants_family`: compactness up to
  breaking at the ends, for data depending on a parameter.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on homotopies of Floer data.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {O : Set P}

/-- **Compactness of Floer pairs of pants for a family of data, up to breaking at the ends.** Let
`O` be an open set of parameters. For every `p ∈ O` let `K_p` be equal to `H_q(t) dt` beyond `T₀` on
each end `q`, for `1`-periodic Hamiltonians `H_q` independent of `p`, and let the structures
`J_p(z, x)`, beyond `T₀` and read in the positive end chart `φ'_r` of every end, be `J_r(t, x)`,
independent of `p`. Let the perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on `O × S × V`,
for `S = ℂ ∖ {0, 1}`, with `J_p(z, x)` tamed by `ω`. Suppose that the suspended Hamiltonian vector
field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally
Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit in the compact set
`B` of every `H'_r` is nondegenerate.

Let `u_n` be Floer pairs of pants in `B` for the data at `p_n`, for parameters in a compact set
`C ⊆ O`, with energy at most `E`, `E ≥ 0`, and with actions tending to `a_r` along every end `r`.
Then along a subsequence `p_n` converges to some `p₀ ∈ C` and `u_n` converges in `C¹`, locally
uniformly on `S`, to a Floer pair of pants in `B` for the data at `p₀` with energy at most `E`,
whose actions tend to some `b_r ∈ [a_r - E, a_r]` along every end `r`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants_family (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J p z x)) {C : Set P}
    (hC : IsCompact C) (hCO : C ⊆ O) {E : ℝ} (hE₀ : 0 ≤ E) {a : Puncture → ℝ} {p : ℕ → P}
    (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPants (K (p n)) (J (p n)) H B E a) :
    ∃ (φ : ℕ → ℕ) (b : Puncture → ℝ), StrictMono φ ∧ (∀ r, b r ∈ Icc (a r - E) (a r)) ∧
      ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E b,
          TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
          TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
            thricePuncturedSphereReal := by
  have huE (n : ℕ) := setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants (hu n)
  obtain ⟨φ, p₀, v, hφ, hp₀, hpφ, hv, hvB, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_forall_mem
      (hO.prod isOpen_thricePuncturedSphereReal) hKs hKt hJ (fun q hq ↦ hJt q.1 hq.1 q.2 hq.2) hB hC
      isOpen_thricePuncturedSphereReal (prod_mono hCO subset_rfl) hp
      (fun n ↦ contDiffOn_one_of_mem_floerPairsOfPants (hu n))
      (fun n ↦ mapsTo_of_mem_floerPairsOfPants (hu n))
      (fun n _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants (hu n))
      fun D hD _ ↦ ⟨E, fun n ↦ (lintegral_mono_set hD).trans (huE n)⟩
  -- The energy is lower semicontinuous.
  replace hvE := (hvE _ subset_rfl isOpen_thricePuncturedSphereReal.measurableSet).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ huE (φ n)))
  -- The data at each parameter are smooth.
  have hs (c : O) : MapsTo (fun q : (ℝ × ℝ) × V ↦ (((c : P), q.1), q.2))
      (thricePuncturedSphereReal ×ˢ univ) ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) :=
    fun q hq ↦ ⟨⟨c.property, hq.1⟩, mem_univ _⟩
  have hsm (c : O) : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × V ↦ (((c : P), q.1), q.2) := by
    fun_prop
  obtain ⟨b, hb, hvb⟩ := exists_mem_floerPairsOfPants_of_tendstoLocallyUniformlyOn
    (K := fun c : O ↦ K c) (J := fun c ↦ J c) (fun c ↦ hKH c c.property) hH hB
    (fun r t x _ ↦ forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Tames
      (fun z hz x _ ↦ hJt p₀ (hCO hp₀) z hz x) (hJeq p₀ (hCO hp₀) r) t x (mem_univ x))
    (fun c ↦ hJeq c c.property) hL hnd (fun c ↦ hKs.comp (hsm c).contDiffOn (hs c))
    (fun c ↦ hKt.comp (hsm c).contDiffOn (hs c)) (fun c ↦ hJ.comp (hsm c).contDiffOn (hs c)) hE₀
    (c := fun n ↦ ⟨p (φ n), hCO (hp _)⟩) (fun n ↦ hu (φ n)) (c₀ := ⟨p₀, hCO hp₀⟩) hv hvB hvfl hvE
    hconv hdconv
  exact ⟨φ, b, hφ, hb, p₀, hp₀, hpφ, v, hvb, hconv, hdconv⟩

end TauCeti.SymplecticForm
