/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.ModuliSpace.Compactness
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.ModuliSpace.Monotone
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubbling costs Chern number in the comparison family of a monotone manifold

Let `M` be a closed spherically monotone manifold: the areas of spheres are `τ > 0` times their
first Chern numbers. The comparison between the pair-of-pants product and the quantum product counts
the Floer spheres of a one-parameter family of data
(`TauCeti.SmoothTwoForm.Compatible.IsComparisonSphere`) by their class in the period group, for all
values of the parameter `R ≥ 0` together. This file shows what the formation of bubbles costs in
these counts, for parameters in a compact set `C`.

* **Bubbling costs Chern number** (`exists_subseq_chern_sphereClass_add_sum_le`). Comparison spheres
  of bounded first Chern number have a subsequence, of constant Chern number `d`, which converges
  off finitely many points of the sphere to a comparison sphere `v`, with a pseudoholomorphic sphere
  at every exceptional point, such that the Chern numbers of `v` and of these spheres add up to at
  most `d`. The Chern number of each sphere is positive, so it is at least the minimal Chern number
  `N_C`.
* **Compactness** (`isCompact_setOf_isComparisonSphere`). If the family has no comparison sphere
  over `C` of first Chern number at most `d - N_C`, the space of pairs `(R, u)` with `R ∈ C` and
  `c(A_u) = d` is compact.

The energy of a comparison sphere is not `τ c(A_u)`, but differs from it by the integrated curvature
of the data, which is not small. The inequality for the Chern numbers is nevertheless exact, because
the curvature term converges and all the energy lost in the limit is symplectic area
(`exists_subseq_tendsto_isComparisonSphere_off_finset`).

The exceptional points may be the poles `0`, `1` and `∞`, where a count imposes its incidence
conditions: at such a pole the values of the sequence need not converge to the value of `v`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the exclusion of bubbles by their Chern numbers.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Complex Filter Function HomotopyGroup MeasureTheory
  OnePoint Set Topology TopologicalSpace
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer TauCeti.ThricePuncturedSphere

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {h₀ : ω.Compatible J₀}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
  {H : Puncture → ℝ → M → ℝ}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} {τ : ℝ} {C : Set ℝ}
  (hJp : ∀ q, Periodic (J q) 1)
  (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J q p.1).toEndomorphism p.2)))
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
  (hτ : ∀ y b, a (hurewiczIntHom M y 1 b) = τ * c (hurewiczIntHom M y 1 b)) (hτ₀ : 0 < τ)
  (hC : IsCompact C) (hC₀ : C ⊆ Ici 0)

include hH hHs ha hτ hτ₀ hC₀ in
/-- A sequence of comparison spheres of bounded Chern number has a subsequence of constant Chern
number. -/
private theorem exists_subseq_chern_eq {R : ℕ → ℝ} (hRC : ∀ n, R n ∈ C)
    {u : ℕ → OnePoint ℂ → M} (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n)) {N : ℤ}
    (hN : ∀ n, PeriodGroup.chern _ _ ((hu n).sphereClass a c) ≤ N) :
    ∃ (φ : ℕ → ℕ) (d : ℤ), StrictMono φ ∧
      ∀ n, PeriodGroup.chern _ _ ((hu (φ n)).sphereClass a c) = d := by
  have hfin := finite_setOf_sphereClass_chern_le (h₀ := h₀) (J := J) (hJ := hJ) hH
    (fun q ↦ (hHs q).of_le (by simp)) ha hτ hτ₀ N
  have := hfin.to_subtype
  obtain ⟨κ, hκ⟩ := Finite.exists_infinite_fiber fun n : ℕ ↦
    (⟨(hu n).sphereClass a c, hN n, R n, hC₀ (hRC n), u n, hu n, rfl⟩ :
      {κ : SphericalPeriodGroup a c | PeriodGroup.chern _ _ κ ≤ N ∧ ∃ R ≥ 0, ∃ u,
        ∃ hu : h₀.IsComparisonSphere J hJ H R u, hu.sphereClass a c = κ})
  obtain ⟨φ, hφ, hφκ⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hκ))
  exact ⟨φ, PeriodGroup.chern _ _ κ.val, hφ, fun n ↦
    congrArg (fun κ ↦ PeriodGroup.chern _ _ κ.val) (hφκ n)⟩

include hJp hJs hH hHs ha hτ hτ₀ hC hC₀ in
/-- **Bubbling costs Chern number.** Let `M` be closed and spherically monotone: the areas of
spheres are `τ > 0` times their first Chern numbers. Let `u n` be comparison spheres for parameters
`R n` in a compact set `C ⊆ [0, ∞)`, with first Chern numbers at most `N`. Then there are a
subsequence `φ` along which the first Chern number is a constant `d` and the parameters converge to
some `R₀ ∈ C`, a comparison sphere `v` for `R₀`, and a finite set `Z` of points of the Riemann
sphere, such that `u (φ n) → v` off `Z`, jointly in `n` and the point, and every `z ∈ Z` carries a
smooth sphere `b z`, pseudoholomorphic for the structure frozen at `z`, whose first Chern number is
positive and at least the minimal Chern number `N_C`, with

`c(A_v) + ∑_{z ∈ Z} c(b z) ≤ d`.

So every bubble lowers the first Chern number of the limit by at least `N_C`, and the expected
dimension by at least `2 N_C`. -/
theorem exists_subseq_chern_sphereClass_add_sum_le {R : ℕ → ℝ} (hRC : ∀ n, R n ∈ C)
    {u : ℕ → OnePoint ℂ → M} (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n)) {N : ℤ}
    (hN : ∀ n, PeriodGroup.chern _ _ ((hu n).sphereClass a c) ≤ N) :
    ∃ (φ : ℕ → ℕ) (d : ℤ), StrictMono φ ∧
      (∀ n, PeriodGroup.chern _ _ ((hu (φ n)).sphereClass a c) = d) ∧
      ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
      ∃ (v : OnePoint ℂ → M) (hv : h₀.IsComparisonSphere J hJ H R₀ v) (Z : Finset (OnePoint ℂ))
        (b : OnePoint ℂ → C(OnePoint ℂ, M)),
        (∀ z ∉ Z, Tendsto (fun p : ℕ × OnePoint ℂ ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        (∀ z ∈ Z, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (b z) ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (z.elim J₀ (h₀.cappedComparisonAlmostComplex J hJ R₀)) (b z) ∧
          0 < PeriodGroup.chern _ _ (SphericalPeriodGroup.ofSphere a c (b z)) ∧
          (PeriodGroup.minChernNumber (a.comp (sphericalClasses M 1).subtype)
            (c.comp (sphericalClasses M 1).subtype) : ℤ) ≤
              PeriodGroup.chern _ _ (SphericalPeriodGroup.ofSphere a c (b z))) ∧
        PeriodGroup.chern _ _ (hv.sphereClass a c) +
          ∑ z ∈ Z, PeriodGroup.chern _ _ (SphericalPeriodGroup.ofSphere a c (b z)) ≤ d := by
  obtain ⟨φ, d, hφ, hd⟩ := exists_subseq_chern_eq hH hHs ha hτ hτ₀ hC₀ hRC hu hN
  -- The area of a sphere is `τ` times its Chern number.
  have harea (f : C(OnePoint ℂ, M)) :
      sphereIntegral ω.val (f ∞) (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧) =
        τ * PeriodGroup.chern _ _ (SphericalPeriodGroup.ofSphere a c f) := by
    rw [← SphericalPeriodGroup.area_ofSphere_eq_sphereIntegral c f (ha _)]
    exact PeriodGroup.area_eq_mul_chern
      (SphericalPeriodGroup.area_eq_mul_chern_of_forall_hurewiczIntHom hτ) _
  have hareaS {R : ℝ} {f : OnePoint ℂ → M} (hf : h₀.IsComparisonSphere J hJ H R f) :
      sphereIntegral ω.val (f ∞) (HomotopyGroup.map ⟨f, hf.contMDiff.continuous⟩ rfl
        ⟦riemannSphereSquare⟧) = τ * PeriodGroup.chern _ _ (hf.sphereClass a c) := by
    rw [IsComparisonSphere.sphereClass_def]
    exact harea ⟨f, hf.contMDiff.continuous⟩
  obtain ⟨ψ, hψ, R₀, hR₀, hRψ, v, hv, Z, b, hlim, hb, hle⟩ :=
    exists_subseq_tendsto_isComparisonSphere_off_finset ((SmoothForm.isClosed_def _).2 hdσ) hJp hJs
      hH hHs hC hC₀ (fun n ↦ hRC (φ n)) (fun n ↦ hu (φ n)) (A := τ * d)
      (tendsto_const_nhds.congr fun n ↦ hd n ▸ (hareaS (hu (φ n))).symm)
  refine ⟨φ ∘ ψ, d, hφ.comp hψ, fun n ↦ hd _, R₀, hR₀, hRψ, v, hv, Z, b, hlim, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨hbs, hbhol, hbpos⟩ := hb z hz
    have hpos := Int.cast_pos.1 (pos_of_mul_pos_right (harea (b z) ▸ hbpos) hτ₀.le)
    exact ⟨hbs, hbhol, hpos, Int.le_of_dvd hpos (PeriodGroup.minChernNumber_dvd_chern _ _ _)⟩
  · simp only [harea, ← Finset.mul_sum] at hle
    rw [hareaS hv, ← mul_add] at hle
    exact_mod_cast le_of_mul_le_mul_left hle hτ₀

include hJp hJs hH hHs ha hτ hτ₀ hC hC₀ in
/-- **Compactness of the parametrized comparison spheres in a monotone manifold.** Let `M` be closed
and spherically monotone, with minimal Chern number `N_C`, and let `C ⊆ [0, ∞)` be compact. If no
member `R ∈ C` of the comparison family has a comparison sphere of first Chern number at most
`d - N_C`, then the space of pairs `(R, u)`, with `R ∈ C` and `u` a comparison sphere of first Chern
number `d` for `R`, is compact in `ℝ × C(S², M)`: there is not enough Chern number left for a bubble
to form. -/
theorem isCompact_setOf_isComparisonSphere {d : ℤ}
    (hd : ∀ R ∈ C, ∀ v, ∀ hv : h₀.IsComparisonSphere J hJ H R v,
      d < PeriodGroup.chern _ _ (hv.sphereClass a c) +
        PeriodGroup.minChernNumber (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)) :
    IsCompact {p : ℝ × C(OnePoint ℂ, M) | p.1 ∈ C ∧
      ∃ hu : h₀.IsComparisonSphere J hJ H p.1 p.2,
        PeriodGroup.chern _ _ (hu.sphereClass a c) = d} := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  let := metrizableSpaceMetric M
  refine isCompact_iff_isSeqCompact.2 fun p hp ↦ ?_
  choose hpC hu hpd using hp
  obtain ⟨φ, d', hφ, hd', R₀, hR₀, hRφ, v, hv, Z, b, hlim, hb, hle⟩ :=
    exists_subseq_chern_sphereClass_add_sum_le hJp hJs hH hHs ha hτ hτ₀ hC hC₀ hpC hu
      fun n ↦ (hpd n).le
  obtain rfl : d' = d := (hd' 0).symm.trans (hpd _)
  have hdv := hd R₀ hR₀ v hv
  -- One bubble would push the Chern number of the limit down to `d - N_C`.
  obtain rfl : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    have := Finset.single_le_sum (fun z hz ↦ (hb z hz).2.2.1.le) hz
    linarith [(hb z hz).2.2.2]
  rw [Finset.sum_empty, add_zero] at hle
  -- The Chern number of the limit is `d`, since both are multiples of `N_C`.
  have hdvd := dvd_sub (hpd 0 ▸ PeriodGroup.minChernNumber_dvd_chern _ _ ((hu 0).sphereClass a c))
    (PeriodGroup.minChernNumber_dvd_chern _ _ (hv.sphereClass a c))
  have hvd := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.2 hle) (by linarith) hdvd
  refine ⟨(R₀, ⟨v, hv.contMDiff.continuous⟩), ⟨hR₀, hv, by linarith⟩, φ, hφ,
    hRφ.prodMk_nhds (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ?_)⟩
  rw [← tendstoLocallyUniformlyOn_univ]
  exact (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    hv.contMDiff.continuous.continuousOn).2 fun z _ ↦ hlim z (Finset.notMem_empty z)

end TauCeti.SmoothTwoForm.Compatible
