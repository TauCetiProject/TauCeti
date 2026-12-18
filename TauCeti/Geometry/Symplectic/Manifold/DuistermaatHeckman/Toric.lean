/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.EffectiveQuotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Section
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.AbsolutelyContinuous
import Mathlib.Analysis.Convex.Measure

/-!
# The Duistermaat–Heckman measure of a symplectic toric manifold

Let a torus `G`, a compact connected commutative Lie group with Lie algebra `𝔤`, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and suppose that
`dim M = 2n` with `n = dim G`. So `(M, σ, μ)` is a symplectic toric manifold, with moment polytope
`Δ = conv μ(M)`. This file proves that its Duistermaat–Heckman measure, the pushforward
`μ_* |σⁿ / n!|` of the Liouville measure (`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure`), is

`μ_* |σⁿ / n!| = (2π)ⁿ vol|_Δ`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_eq_smul_restrict`),
where `vol` is the Lebesgue measure on `𝔤*` for which the weight lattice dual to the period lattice
`Λ_ℤ = {ξ | exp (2π ξ) = 1}` has covolume one (`TauCeti.Toric.IsIntegralLattice.dualMeasure`). In
particular the symplectic volume of `M` is `(2π)ⁿ vol(Δ)`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_univ_eq_mul_dualMeasure`). For the
Delzant quotient of a Delzant polytope this is
`TauCeti.Toric.IsDelzant.duistermaatHeckmanMeasure_delzantQuotientSymplecticForm`; here no
classification of toric manifolds is used.

The proof is local over the interior of `Δ`. The action is free over the interior
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range`), so there
the moment map is a submersion with a smooth local section `s`, defined on an open set `U ⊆ 𝔤*`.
Since the fibres of `μ` are orbits
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`), the preimage of
`U` is the saturation of the section, and the section meets every orbit once. For a `ℤ`-basis `R`
of the period lattice and the dual basis `D` of `𝔤*`, the angle map
`(θ, a) ↦ exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ)` computes the Duistermaat–Heckman measure of a saturation
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`): with
`dim M = 2 dim G` the section has no parameter directions, its fibre volume density is `1`, and
over `U` the Duistermaat–Heckman measure is the image of Lebesgue measure on
`(0, 2π)ⁿ × {a | ∑ⱼ aⱼ Dⱼ ∈ U}` under `(θ, a) ↦ ∑ⱼ aⱼ Dⱼ`, which is `(2π)ⁿ` times the Haar
measure of `D`, the lattice-normalized measure. Countably many such `U` cover the interior of `Δ`.
The frontier of the convex set `Δ` is Lebesgue-null, and the Duistermaat–Heckman measure is
absolutely continuous
(`TauCeti.SmoothTwoForm.IsMomentMap.duistermaatHeckmanMeasure_absolutelyContinuous`), so neither
measure charges it.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_eq_smul_restrict`:
  the Duistermaat–Heckman measure of a symplectic toric manifold is `(2π)ⁿ` times the
  lattice-normalized Lebesgue measure on its moment polytope.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_univ_eq_mul_dualMeasure`: its
  symplectic volume is `(2π)ⁿ` times the lattice-normalized volume of the moment polytope.
* `liouvilleMeasure_univ_eq_mul_dualMeasure_quotientKerToPermHom`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: the same volume formula for an action that need not
  be effective, when `dim M` is twice the dimension of the moment image, with the moment polytope
  and lattice of the effective quotient.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 29 and 30.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

variable {n : ℕ} {R : Fin n → E}

/-- **The Duistermaat–Heckman measure over a free chart.** Over an open set `U` of `𝔤*` with a
smooth section `s` of the moment map landing in free orbits, the Duistermaat–Heckman measure is
`(2π)ⁿ` times the Haar measure of the basis `B` dual to a basis `R` of the period lattice. This is
the case of no parameters, `r = 0`, of the Duistermaat–Heckman measure of the saturation of a
section (`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`), whose
fibre volume density is then the constant `1`. -/
private theorem restrict_duistermaatHeckmanMeasure_eq {s : StrongDual ℝ E → M} [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [Fact (finrank ℝ E' = 2 * n)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hfree : ∀ y ∈ U, MulAction.stabilizer G (s y) = ⊥)
    (hfib : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∃ g : G, g • s (LinearMap.toContinuousLinearMap (μ x)) = x)
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRD : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) :
    (σ.duistermaatHeckmanMeasure n
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
      ENNReal.ofReal (2 * Real.pi) ^ n • B.addHaar.restrict U := by
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  -- The section, read with no parameters.
  have hs' : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * 0) → ℝ)) 𝓘(ℝ, E') ∞
      (fun p : StrongDual ℝ E × (Fin (2 * 0) → ℝ) ↦ s p.1) (U ×ˢ univ) :=
    hs.comp (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn fun _ hp ↦ hp.1
  -- A point of `U` is recovered from the moment map, so the section meets every orbit once.
  have hinj : ∀ p ∈ U ×ˢ (univ : Set (Fin (2 * 0) → ℝ)), ∀ p' ∈ U ×ˢ univ, ∀ g : G,
      g • s p.1 = s p'.1 → p = p' := by
    intro p hp p' hp' g hg
    refine Prod.ext ?_ (funext fun i ↦ absurd i.isLt (by simp))
    rw [← hμs _ hp.1, ← hμs _ hp'.1, ← hg, h.apply_smul_eq]
  -- Since the fibres over `U` are orbits, the saturation of the section is the preimage of `U`.
  have hsat : {x | ∃ g : G, ∃ p ∈ U ×ˢ (univ : Set (Fin (2 * 0) → ℝ)), g • s p.1 = x} =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' U := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨g, p, hp, rfl⟩
      simpa [h.apply_smul_eq, hμs _ hp.1] using hp.1
    · obtain ⟨g, hg⟩ := hfib x hx
      exact ⟨g, (LinearMap.toContinuousLinearMap (μ x), 0), ⟨hx, mem_univ _⟩, hg⟩
  rw [duistermaatHeckmanMeasure_def, Measure.restrict_map hμ hU.measurableSet, ← hsat]
  refine (h.map_liouvilleMeasure_restrict_eq B (hU.prod isOpen_univ) hs' (fun p hp ↦ hμs _ hp.1)
    (fun p hp ↦ hfree _ hp.1) hinj hexp hRD hper hlat (zero_add n)).trans ?_
  congr 1
  -- With no parameters, the fibre volume density is the constant `1`.
  set L : (Fin n → ℝ) → StrongDual ℝ E := fun a ↦ ∑ j, a j • B j
  have hLc : Continuous L := by fun_prop
  -- The coordinates in `B` carry Lebesgue measure to the Haar measure of `B`.
  have hLvol : volume.map L = B.addHaar := by
    have hB : (Pi.basisFun ℝ (Fin n)).map B.equivFunL.symm.toLinearEquiv = B :=
      Basis.eq_of_apply_eq fun i ↦ by
        rw [Basis.map_apply, Pi.basisFun_apply]
        exact _root_.Basis.equivFun_symm_single B i
    have hL : L = B.equivFunL.symm := funext fun a ↦ (B.equivFun_symm_apply a).symm
    rw [hL, ← Basis.addHaar_basisFun, Module.Basis.map_addHaar, hB]
  have hV : {q : (Fin n → ℝ) × (Fin (2 * 0) → ℝ) | (∑ j, q.1 j • B j, q.2) ∈ U ×ˢ univ} =
      (L ⁻¹' U) ×ˢ univ := Set.ext fun q ↦ by simp [L]
  -- The map `(a, b) ↦ ∑ⱼ aⱼ Bⱼ` reads only the action coordinates `a`.
  have hLfst : (fun q : (Fin n → ℝ) × (Fin (2 * 0) → ℝ) ↦ ∑ j, q.1 j • B j) = L ∘ Prod.fst := rfl
  simp_rw [SmoothTwoForm.fiberVolumeDensity_zero, abs_one, ENNReal.ofReal_one]
  rw [withDensity_const, one_smul, hV, hLfst, ← Measure.map_map hLc.measurable measurable_fst]
  -- The first marginal of the restricted product measure.
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.map_fst_prod,
    Measure.restrict_apply_univ]
  -- The parameter space is a point, of volume one.
  rw [show (volume : Measure (Fin (2 * 0) → ℝ)) univ = 1 from
      Measure.pi_empty_univ (α := Fin 0) _, one_smul,
    ← Measure.restrict_map hLc.measurable (hU.measurableSet), hLvol]

/-! ### The Duistermaat–Heckman measure of a symplectic toric manifold -/

/-- **A free chart at every interior point of the moment polytope.** Every interior point `y₀` of
the moment polytope of a symplectic toric manifold has an open neighbourhood inside the interior
on which the Duistermaat–Heckman measure is `(2π)ⁿ` times the Haar measure of `B`: the action is
free over the interior, so the moment map is a submersion there and has a local section. -/
private theorem exists_isOpen_restrict_duistermaatHeckmanMeasure_eq [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [CompactSpace G] [FaithfulSMul G M] [MeasurableSpace M] [BorelSpace M]
    [Fact (finrank ℝ E' = 2 * n)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRD : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) {y₀ : StrongDual ℝ E}
    (hy₀ : y₀ ∈ interior (convexHull ℝ
      (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)))) :
    ∃ U, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ interior (convexHull ℝ
        (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) ∧
      (σ.duistermaatHeckmanMeasure n
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
        ENNReal.ofReal (2 * Real.pi) ^ n • B.addHaar.restrict U := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  have hconv : Convex ℝ (range μ') := by
    have := (h.toIsMomentMap.convex_range hσ h.mpullback_smul).linear_image
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
    rwa [← range_comp] at this
  obtain ⟨x₀, hx₀⟩ : y₀ ∈ range μ' := hconv.convexHull_eq ▸ interior_subset hy₀
  have hstab (x : M) (hx : μ' x ∈ interior (convexHull ℝ (range μ'))) :
      MulAction.stabilizer G x = ⊥ :=
    h.toIsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range hσ h.mpullback_smul
      hdim.le hx
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E) μ' x₀) :=
    (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
      (hσ.isNondegenerate.nondegenerate_bilinFormAt x₀)).2
      ((h.toIsMomentMap.stabilizer_eq_bot_iff_isotropy_eq_bot hσ h.mpullback_smul hdim.le).1
        (hstab x₀ (hx₀ ▸ hy₀)))
  obtain ⟨U₁, hU₁, hxU₁, s, -, hs, hμs⟩ :=
    (h.toIsMomentMap.contMDiff_toContinuousLinearMap.contMDiffOn
      |>.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ x₀) (by simp)
        hsurj).exists_contMDiffOn_section
  refine ⟨U₁ ∩ interior (convexHull ℝ (range μ')), hU₁.inter isOpen_interior,
    ⟨hx₀ ▸ hxU₁, hy₀⟩, inter_subset_right, ?_⟩
  refine restrict_duistermaatHeckmanMeasure_eq (R := R) (s := s) h B (hU₁.inter isOpen_interior)
    (hs.mono inter_subset_left) (fun y hy ↦ hμs y hy.1)
    (fun y hy ↦ hstab _ (by
      have hy' : μ' (s y) = y := hμs y hy.1
      rw [hy']
      exact hy.2)) (fun x hx ↦ ?_) hexp hRD hper hlat
  -- Every point over `U` lies in the orbit of the section, since the fibres are orbits.
  exact (h.apply_eq_apply_iff_exists_smul_eq hσ hdim _ x).1
    ((LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).injective
      (hμs _ hx.1))

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsTopologicalGroup G] [CompactSpace G]
  [ConnectedSpace G] [FaithfulSMul G M] [MeasurableSpace M] [BorelSpace M]
  [Fact (finrank ℝ E' = 2 * n)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]

/-- **A lattice-normalized free chart at every interior point.** For a basis `b` of the period
lattice, the vectors `Rᵢ = b i` of the Lie algebra and the dual basis `Dⱼ` of `𝔤*` satisfy the
lattice hypotheses of the free charts, and the Haar measure of `D` is the lattice-normalized
measure. -/
private theorem exists_restrict_duistermaatHeckmanMeasure_interior (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {y₀ : StrongDual ℝ E}
    (hy₀ : y₀ ∈ interior (convexHull ℝ
      (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)))) :
    ∃ U, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ interior (convexHull ℝ
        (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) ∧
      (σ.duistermaatHeckmanMeasure n
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (isIntegralLattice_periodLatticeMap I G).dualMeasure.restrict U := by
  set hL := isIntegralLattice_periodLatticeMap I G
  have hn : finrank ℝ E = n := by
    have := (Fact.out : finrank ℝ E' = 2 * n)
    omega
  have := hL.free
  have := hL.finite
  let b : Basis (Fin n) ℤ (periodLattice I G) :=
    Module.finBasisOfFinrankEq ℤ _ (hL.finrank_eq.trans hn)
  rw [← hL.addHaar_dualBasis b]
  refine exists_isOpen_restrict_duistermaatHeckmanMeasure_eq (R := fun i ↦ periodLatticeMap I G
    (b i)) h hσ hdim (hL.dualBasis b) (fun g ↦ ?_) (fun i j ↦ hL.dualBasis_apply_apply b j i)
    (fun i ↦ (mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 ⟨b i, rfl⟩) (fun v hv j ↦ ?_) hy₀
  · obtain ⟨ξ, hξ⟩ := mulInvariantExpAddMonoidHom_surjective (I := I) (G := G) (Additive.ofMul g)
    rw [mulInvariantExpAddMonoidHom_apply, Additive.ofMul.injective.eq_iff] at hξ
    exact ⟨ξ, hξ⟩
  · obtain ⟨m, rfl⟩ := (mulInvariantExp_two_pi_smul_eq_one_iff I G v).1 hv
    exact ⟨b.repr m j, hL.dualBasis_apply_apply_eq_repr b j m⟩

/-- **The Duistermaat–Heckman measure of a symplectic toric manifold.** Let a torus `G` act
effectively on a compact connected symplectic manifold `(M, σ)` of dimension `2n = 2 dim G` with
moment map `μ`. Then the pushforward `μ_* |σⁿ / n!|` of the Liouville measure is `(2π)ⁿ` times the
Lebesgue measure on the moment polytope `Δ = conv μ(M)`, normalized so that the weight lattice dual
to the period lattice `Λ_ℤ = {ξ | exp (2π ξ) = 1}` has covolume one. -/
theorem duistermaatHeckmanMeasure_eq_smul_restrict (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    σ.duistermaatHeckmanMeasure n
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.restrict
          (convexHull ℝ
            (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) := by
  set ν := (isIntegralLattice_periodLatticeMap I G).dualMeasure
  set μ' : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  set Δ := convexHull ℝ (range μ')
  set DH := σ.duistermaatHeckmanMeasure n μ'
  have hμ : Measurable μ' := h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  -- The interior of `Δ` is covered by countably many free charts.
  have hS : DH.restrict (interior Δ) =
      (ENNReal.ofReal (2 * Real.pi) ^ n • ν.restrict Δ).restrict (interior Δ) := by
    choose U hU hyU hUS hUeq using fun y : interior Δ ↦
      exists_restrict_duistermaatHeckmanMeasure_interior (n := n) h hσ hdim y.property
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
    have hcover : ⋃ y ∈ T, U y = interior Δ := hTU.trans (Subset.antisymm (iUnion_subset hUS)
      fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyU _⟩)
    rw [← hcover, Measure.restrict_biUnion_congr hTc]
    intro y _
    rw [hUeq y, Measure.restrict_smul, Measure.restrict_restrict (hU y).measurableSet,
      inter_eq_left.2 ((hUS y).trans interior_subset)]
  -- Both measures vanish off the interior: `μ` lands in `Δ`, and the frontier of `Δ` is null.
  have hfr : ν (frontier Δ) = 0 := (convex_convexHull ℝ _).addHaar_frontier ν
  have hsub : (interior Δ)ᶜ ⊆ Δᶜ ∪ frontier Δ := fun y hy ↦ by
    by_cases hyΔ : y ∈ Δ
    · exact Or.inr ⟨subset_closure hyΔ, hy⟩
    · exact Or.inl hyΔ
  have h1 : DH (interior Δ)ᶜ = 0 := by
    let _ : MeasurableSpace E' := borel E'
    have : BorelSpace E' := ⟨rfl⟩
    refine measure_mono_null hsub (measure_union_null (measure_mono_null
      (compl_subset_compl.2 (subset_convexHull ℝ _)) ?_)
      ((h.toIsMomentMap.duistermaatHeckmanMeasure_absolutelyContinuous hσ.isNondegenerate ν) hfr))
    -- `DH` is the pushforward of the Liouville measure, by definition.
    rw [show DH = (σ.liouvilleMeasure n).map μ' from
        duistermaatHeckmanMeasure_def (σ := σ) (n := n) (μ := μ'),
      Measure.map_apply_of_aemeasurable hμ.aemeasurable (isCompact_range
        h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous).isClosed.measurableSet.compl]
    exact measure_mono_null (fun x hx ↦ hx (mem_range_self x)) measure_empty
  have h2 : (ENNReal.ofReal (2 * Real.pi) ^ n • ν.restrict Δ) (interior Δ)ᶜ = 0 := by
    rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply isOpen_interior.measurableSet.compl,
      measure_mono_null (fun y (hy : y ∈ (interior Δ)ᶜ ∩ Δ) ↦
        (⟨subset_closure hy.2, hy.1⟩ : y ∈ closure Δ \ interior Δ)) hfr, smul_zero]
  rw [← Measure.restrict_add_restrict_compl (μ := DH) isOpen_interior.measurableSet,
    ← Measure.restrict_add_restrict_compl (μ := ENNReal.ofReal (2 * Real.pi) ^ n • ν.restrict Δ)
      isOpen_interior.measurableSet, hS, Measure.restrict_eq_zero.2 h1,
    Measure.restrict_eq_zero.2 h2]

/-- **The symplectic volume of a symplectic toric manifold** is `(2π)ⁿ` times the
lattice-normalized volume of its moment polytope. -/
theorem liouvilleMeasure_univ_eq_mul_dualMeasure (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    σ.liouvilleMeasure n univ = ENNReal.ofReal (2 * Real.pi) ^ n *
      (isIntegralLattice_periodLatticeMap I G).dualMeasure
        (convexHull ℝ
          (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) := by
  rw [← duistermaatHeckmanMeasure_univ
      h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable,
    duistermaatHeckmanMeasure_eq_smul_restrict h hσ hdim, FunLike.coe_smul, Pi.smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul]

omit [T2Space G] [FaithfulSMul G M] [MeasurableSpace (StrongDual ℝ E)]
  [BorelSpace (StrongDual ℝ E)] in
/-- **The symplectic volume of a Hamiltonian torus manifold of complexity zero.** Let a torus `G`
act, not necessarily effectively, on a compact connected symplectic manifold `(M, σ)` with moment
map `μ`, and suppose that `dim M = 2n`, where `n` is the dimension of the moment image `μ(M)`.
Then `M` is a symplectic toric manifold for the effective quotient `G ⧸ K`, `K` the kernel of the
action, whose dimension is `n`
(`TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom`). So for every moment
map `ν` of `G ⧸ K`, such as the descent of `μ`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom`), the symplectic
volume of `M` is `(2π)ⁿ` times the volume of the moment polytope `conv ν(M)`, for the Lebesgue
measure normalized by the period lattice of `G ⧸ K`. -/
theorem liouvilleMeasure_univ_eq_mul_dualMeasure_quotientKerToPermHom
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hn : finrank ℝ (vectorSpan ℝ (range μ)) = n)
    (hK : IsClosed ((MulAction.toPermHom G M).ker : Set G))
    [MeasurableSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker))]
    [BorelSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker))] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
    haveI : IsClosed ((MulAction.toPermHom G M).ker : Set G) := hK
    ∀ {ν : M → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I
        (MulAction.toPermHom G M).ker) (G ⧸ (MulAction.toPermHom G M).ker))},
      haveI := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := 𝓘(ℝ, E')) (M := M) hK
      σ.HamiltonianTorusData ν →
      σ.liouvilleMeasure n univ = ENNReal.ofReal (2 * Real.pi) ^ n *
        (isIntegralLattice_periodLatticeMap
          𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker)
          (G ⧸ (MulAction.toPermHom G M).ker)).dualMeasure
          (convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) :
            StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker)))) := by
  intro ν hν
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have : IsClosed ((MulAction.toPermHom G M).ker : Set G) := hK
  have := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := 𝓘(ℝ, E')) (M := M) hK
  -- `G ⧸ K` is a torus acting effectively, of dimension `n`.
  have : ConnectedSpace (G ⧸ (MulAction.toPermHom G M).ker) :=
    inferInstanceAs (ConnectedSpace (Quotient _))
  refine hν.liouvilleMeasure_univ_eq_mul_dualMeasure hσ ?_
  rw [h.toIsMomentMap.finrank_quotientModelSpace_ker_toPermHom hσ.isNondegenerate, hn]
  exact Fact.out

end TauCeti.SmoothTwoForm.HamiltonianTorusData
