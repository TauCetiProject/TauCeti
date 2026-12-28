/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness of Floer solutions in a symplectic vector space

Let `u_n` be solutions of the Floer equation `(du - X_K)^{0,1} = 0` on an open set `U ⊆ ℝ × ℝ`, for
domain-dependent data on a symplectic vector space `V`, with values in a compact set. If their
derivatives are bounded on every compact subset of `U`, uniformly in `n`, then by the Arzelà–Ascoli
theorem and elliptic regularity a subsequence converges in `C¹`, locally uniformly on `U`, to a
smooth solution, and the energy of the limit over every measurable `S ⊆ U` is at most the `liminf`
of the energies of the `u_n` over `S`. The same holds for data depending smoothly on a parameter,
for solutions at parameters in a compact set: along the subsequence the parameters converge too, and
the limit solves the equation at the limit parameter.

A symplectic vector space contains no nonconstant pseudoholomorphic sphere of finite energy, so the
derivative bounds hold as soon as the energies of the `u_n` are bounded over every compact subset of
`U` (`TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling`): there are no bubbling points.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le_family`: solutions for a family
  of data, at parameters in a compact set, with values in a compact set and derivatives bounded on
  compact sets, have a subsequence converging in `C¹`, along which the parameters converge.
  `contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family` is elliptic regularity at one parameter.
* In the same namespace, `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le`: the
  same for one datum, as the constant family over a point.
* In the same namespace,
  `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le`: the same
  for solutions with locally bounded energy.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.6, on the absence of bubbling, and
  Appendix B.4, on elliptic bootstrapping.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {W : Set (P × (ℝ × ℝ))}

/-- **Elliptic regularity at one parameter.** Let the structures `J(p, z, x)` be of class `C^ℓ` and
the Hamiltonians `K_s(p, z, x)` and `K_t(p, z, x)` of class `C^{ℓ + 1}` on `W × V`, for a set `W`
of pairs `(p, z)` of a parameter and a point of the plane, and let `U` be an open set with
`(p, z) ∈ W` for `z ∈ U`. Then a `C¹` solution on `U` of the Floer equation at `p` is of class
`C^ℓ` on `U`. -/
theorem contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family (ω : SymplecticForm V) {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry (uncurry Kt)) (W ×ˢ univ)) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {p : P} (hm : MapsTo (Prod.mk p) U W) {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (f z))
      (ω.perturbedFDeriv (Ks p) (Kt p) f z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiffOn ℝ ℓ f U :=
  ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv (J := J p) hU (hU.prod isOpen_univ)
    (hJ.comp_prodMap_prodMk_right hm) (hKs.comp_prodMap_prodMk_right hm)
    (hKt.comp_prodMap_prodMk_right hm) (fun _ hz ↦ ⟨hz, mem_univ _⟩) hf hfl

variable [FiniteDimensional ℝ P]

/-- **Floer solutions with bounded derivatives have a `C¹`-convergent subsequence, for a family of
data.** Let the perturbation `K_s ds + K_t dt` and `J(p, z, x)` be smooth on `W × V`, for an open
set `W` of pairs `(p, z)` of a parameter and a point of the plane. Let `C` be a compact set of
parameters and `U` an open set with `C × U ⊆ W`. Let `u_n` be `C¹` solutions on `U` of the Floer
equation at parameters `p_n ∈ C`, with values in the compact set `K`, whose derivatives are bounded
on every compact subset of `U`, uniformly in `n`.

Then along a subsequence the parameters converge to some `p₀ ∈ C`, and the `u_n` converge in `C¹`,
locally uniformly on `U`, to a smooth solution `v` at `p₀`, with values in `K`. The energy of `v`
over every measurable `S ⊆ U` is at most the `liminf` of the energies of the subsequence. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le_family
    (ω : SymplecticForm V) (hW : IsOpen W)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    {K : Set V} (hK : IsCompact K) {C : Set P} (hC : IsCompact C) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hCU : C ×ˢ U ⊆ W) {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) z (u n z)) (ω.perturbedFDeriv (Ks (p n)) (Kt (p n)) (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hbd : ∀ D, IsCompact D → D ⊆ U → ∃ M, ∀ n, ∀ z ∈ D, ‖fderiv ℝ (u n) z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (p₀ : P) (v : ℝ × ℝ → V), StrictMono φ ∧ p₀ ∈ C ∧
      Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧ ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ z (v z))
        (ω.perturbedFDeriv (Ks p₀) (Kt p₀) v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ U, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v z) ≤
          liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal
            (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) z)) atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hle {n : ℕ} : ((n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hsm {q : P} (hq : q ∈ C) {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) :=
    ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family hJ (hKs.of_le (by simp))
      (hKt.of_le (by simp)) hU (fun _ hz ↦ hCU ⟨hq, hz⟩) hf
  -- By Arzelà–Ascoli a subsequence converges to a map `v`, and its parameters to `p₀ ∈ C`.
  obtain ⟨p₀, hp₀, φ₀, hφ₀, hpφ₀⟩ := hC.tendsto_subseq hp
  obtain ⟨φ₁, hφ₁, v, -, hconv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    hU (equicontinuousOn_of_forall_isCompact_norm_fderiv_le hU
      (fun n ↦ (hu (φ₀ n)).differentiableOn one_ne_zero)
      fun D hD hDU ↦ (hbd D hD hDU).imp fun M hM n ↦ hM (φ₀ n)) fun z hz ↦ ⟨K, hK, fun n ↦ huK _ hz⟩
  set φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hpφ : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) := hpφ₀.comp hφ₁.tendsto_atTop
  have hconv' : TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U := hconv
  have hvK : MapsTo v U K := fun z hz ↦
    hK.isClosed.mem_of_tendsto (hconv'.tendsto_at hz) (.of_forall fun n ↦ huK (φ n) hz)
  -- The derivatives converge too, and the limit is a solution, smooth by elliptic regularity.
  have hX := ω.contDiffOn_hamiltonianOneForm_family (Ks := Ks) (Kt := Kt) (n := 1) hW
    (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
  have hvW (z : ℝ × ℝ) (hz : z ∈ U) : ((p₀, z), v z) ∈ W ×ˢ (univ : Set V) :=
    ⟨hCU ⟨hp₀, hz⟩, mem_univ _⟩
  obtain ⟨hv, hdconv, hvfl⟩ :=
    Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric
      (hW.prod isOpen_univ) (hJ.of_le (hle (n := 1))) hX hU hpφ hvW
      (fun n ↦ hsm (hp _) (hu (φ n)) (hfl (φ n))) (fun n z _ w ↦ by simp)
      (fun n z hz ↦ (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub
        (J := J (p (φ n)))).1 (hfl (φ n) z hz))
      (fun D hD hDU ↦ (hbd D hD hDU).imp fun M hM n ↦ hM (φ n)) fun z hz ↦ hconv'.tendsto_at hz
  have hvfl' (z : ℝ × ℝ) (hz : z ∈ U) :=
    (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub (J := J p₀)).2
      (hvfl z hz)
  -- The energy is lower semicontinuous.
  refine ⟨φ, p₀, v, hφ₀.comp hφ₁, hp₀, hpφ, hsm hp₀ hv hvfl', hvK, hvfl',
    fun S hSU hS ↦ ω.setLIntegral_floerEnergyDensity_le_liminf_family hW hU hCU
      (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2))) (fun n ↦ hp _) hp₀ hpφ
      (fun n ↦ hu (φ n)) hconv' hdconv hSU hS, hconv', hdconv⟩

end Family

variable {Ks Kt : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {U : Set (ℝ × ℝ)}

/-- **Floer solutions with bounded derivatives have a `C¹`-convergent subsequence.** Let the
perturbation `K_s ds + K_t dt` and `J(z, x)` be smooth on `U × V` for an open set `U ⊆ ℝ × ℝ`, and
let `K ⊆ V` be compact. Let `u_n` be `C¹` solutions of the Floer equation `(du - X_K)^{0,1} = 0` for
`J(z, u)` on `U`, with values in `K`, whose derivatives are bounded on every compact subset of `U`,
uniformly in `n`. Then a subsequence converges in `C¹`, locally uniformly on `U`, to a smooth
solution `v` with values in `K`. The energy of `v` over every measurable `S ⊆ U` is at most the
`liminf` of the energies of the subsequence over `S`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le (ω : SymplecticForm V)
    {K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    {u : ℕ → ℝ × ℝ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hbd : ∀ C, IsCompact C → C ⊆ U → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ U, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤
          liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) z))
            atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  -- This is the theorem for the constant family of data over a point.
  obtain ⟨φ, -, v, hφ, -, -, hv, hvK, hvfl, hE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le_family (P := Unit)
      (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (J := fun _ ↦ J) (isOpen_univ.prod hU)
      (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ) (hJ.comp_prodMap_snd univ) hK
      isCompact_univ hU subset_rfl (fun _ ↦ mem_univ ()) hu huK hfl hbd
  exact ⟨φ, v, hφ, hv, hvK, hvfl, hE, hconv, hdconv⟩

/-- **Compactness of Floer solutions in a symplectic vector space.** Let the perturbation
`K_s ds + K_t dt` and `J(z, x)` be smooth on `U × V` for an open set `U ⊆ ℝ × ℝ`, and let `K ⊆ V` be
compact, with `J(z, x)` tamed by `ω` for `z ∈ U` and `x ∈ K`. Let `u_n` be `C¹` solutions of the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on `U`, with values in `K`, whose energies over
every compact subset of `U` are bounded uniformly in `n`. Then a subsequence converges in `C¹`,
locally uniformly on `U`, to a smooth solution with values in `K`, whose energy over every
measurable `S ⊆ U` is at most the `liminf` of the energies of the subsequence over `S`: there are no
bubbling points. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
    (ω : SymplecticForm V) {K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (htame : ∀ z ∈ U, ∀ x ∈ K, ω.Tames (J z x)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∀ C ⊆ U, IsCompact C → ∃ E : ℝ, ∀ n,
      ∫⁻ z in C, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) z) ≤ ENNReal.ofReal E) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ U, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤
          liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) z))
            atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hle {n : ℕ} : ((n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  refine ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le hU hK hKs hKt hJ hu huK
    hfl fun C hC hCU ↦ ?_
  -- The derivatives are bounded on `C`, as the energies are bounded on a compact neighbourhood `L`
  -- of `C` in `U`, and so on its interior.
  obtain ⟨L, hL, -, hCL, hLU⟩ := exists_compact_closed_between hC hU hCU
  obtain ⟨E, hE⟩ := hE L hLU hL
  have hLU' : interior L ×ˢ (univ : Set V) ⊆ U ×ˢ univ :=
    prod_mono (interior_subset.trans hLU) subset_rfl
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      isOpen_interior hC hCL hK ((hKs.of_le (hle (n := 2))).mono hLU')
      ((hKt.of_le (hle (n := 2))).mono hLU') ((hJ.of_le (hle (n := 2))).mono hLU')
      (fun z hz ↦ htame z (hCU hz)) E
  refine ⟨M, fun n ↦ hM ?_ ((huK n).mono_left (interior_subset.trans hLU))
    (fun z hz ↦ hfl n z (hLU (interior_subset hz)))
    ((lintegral_mono_set interior_subset).trans (hE n))⟩
  exact (ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hU (hU.prod isOpen_univ) hJ
    (hKs.of_le (by simp)) (hKt.of_le (by simp)) (fun _ hz ↦ ⟨hz, mem_univ _⟩) (hu n)
    (hfl n)).mono (interior_subset.trans hLU)

end TauCeti.SymplecticForm
