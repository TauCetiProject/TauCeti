/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.Development.Uniqueness
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Monotone
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Openness

/-!
# The largest development inside the domain of a solution of the compressible Euler equations

If the data of a development extend to a classical solution on a larger domain `O`, the domain of
dependence of the data in `O` is a development, and it is the largest one contained in `O`. For
`O = [t₀, ∞) × ℝⁿ` it is the unique maximal development.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.isGreatest_development_of_subset`: the largest
  development contained in the domain of a given solution.
* `TauCeti.CompressibleEuler.EquationOfState.isGreatest_development_of_solution`: the criterion for
  uniqueness of the maximal development, and
  `TauCeti.CompressibleEuler.EquationOfState.Development.isTop_of_solution`, the same criterion in
  the order of developments.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: developments of initial data.
* F. C. Eperon, H. S. Reall and J. J. Sbierski, *Predictability of subluminal and superluminal wave
  equations*, Comm. Math. Phys. 368 (2019), arXiv:1802.03020: the uniqueness criterion for
  quasilinear wave equations.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U U₁ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- A development contained in the domain `O` of a solution with the same data lies in the domain of
dependence of the data in `O`. -/
private theorem IsDevelopment.subset_futureDomainOfDependence
    (h : e.IsDevelopment t₀ Λ S Ubar D U₁) (hU : e.IsSolution O U)
    (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) (hDO : D ⊆ O) :
    D ⊆ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S) := by
  have h' := h.congr (h.eqOn_of_subset hU hDO hdata).symm
  exact h'.futureDomainOfDependence_eq.symm.subset.trans
    (futureDomainOfDependence_mono h.isHalfSpaceDomain hDO Subset.rfl)

/-- The domain of dependence of the data in the domain of a solution, without periods. -/
private theorem isDevelopment_bot (hO : IsHalfSpaceDomain t₀ O) (hU : e.IsSolution O U)
    (hS : IsOpen S) (hSO : {t₀} ×ˢ S ⊆ O) (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    e.IsDevelopment t₀ ⊥ S Ubar
      (futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S)) U := by
  have hS₀ : {t₀} ×ˢ S ⊆ {t₀} ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    prod_mono_right (subset_univ S)
  have hD := isHalfSpaceDomain_futureDomainOfDependence hO hU.continuousOn_acousticalCone
    (fun _ ↦ hU.acousticalCone_fst_pos) hS
  refine ⟨hD, by simp, ?_, hU.mono hD.uniqueDiffOn futureDomainOfDependence_subset, by simp, hdata,
    futureDomainOfDependence_futureDomainOfDependence hS₀⟩
  refine Subset.antisymm (fun p hp ↦ causalPast_inter_singleton_prod_subset hO.subset hS₀ hp.1
    ⟨self_mem_causalPast.2 (futureDomainOfDependence_subset hp.1), hp.2⟩) fun p hp ↦
      ⟨mem_futureDomainOfDependence.2 ⟨hSO hp, fun J x hx _ ↦ ⟨p.1, hx.isGreatest.1, ?_⟩⟩, hS₀ hp⟩
  rwa [hx.apply_fst]

/-- Let the data on `S` be periodic. Then the domain of dependence of `{t₀} × S` in the domain `O`
of a solution `U` with these data is invariant under the periods, and `U` is periodic on it: the
translate of `U` by a period is a solution on `O` with the same data. -/
private theorem add_period_mem_futureDomainOfDependence (hO : IsHalfSpaceDomain t₀ O)
    (hOΛ : ∀ l ∈ Λ, ∀ q ∈ O, (q.1, q.2 + l) ∈ O) (hU : e.IsSolution O U) (hS : IsOpen S)
    (hSΛ : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S) (hSO : {t₀} ×ˢ S ⊆ O)
    (hUbar : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x) (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x)
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Λ) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S)) :
    (q.1, q.2 + l) ∈ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S) ∧
      U (q.1, q.2 + l) = U q := by
  have hadd (r : ℝ × EuclideanSpace ℝ (Fin n)) : r + (0, l) = (r.1, r.2 + l) := by
    simp [Prod.add_def]
  have hbot := isDevelopment_bot hO hU hS hSO hdata
  have hpreimage {A : Set (ℝ × EuclideanSpace ℝ (Fin n))}
      (hA : ∀ k ∈ Λ, ∀ r ∈ A, (r.1, r.2 + k) ∈ A) : (· + ((0 : ℝ), l)) ⁻¹' A = A :=
    AddSubgroup.preimage_add_right_eq (H := (⊥ : AddSubgroup ℝ).prod Λ)
      (by rintro ⟨_, k⟩ ⟨rfl, hk⟩ r hr; simpa [Prod.add_def] using hA k hk r hr) ⟨zero_mem _, hl⟩
  have hOl := hpreimage hOΛ
  have hSl := hpreimage (A := {t₀} ×ˢ S) fun k hk r hr ↦ ⟨hr.1, hSΛ k hk r.2 hr.2⟩
  have hUl : e.IsSolution O fun q ↦ U (q + (0, l)) := by
    simpa [hOl] using hU.comp_smul_add one_ne_zero ((0 : ℝ), l)
  have hdatal (x) (hx : x ∈ S) : U ((t₀, x) + (0, l)) = Ubar x := by
    rw [hadd, hdata _ (hSΛ l hl x hx), hUbar l hl x hx]
  have hpre := futureDomainOfDependence_comp_smul_add (κ := e.acousticalCone U) (D := O)
    (S := {t₀} ×ˢ S) one_pos ((0 : ℝ), l)
  simp only [one_smul, hOl, hSl] at hpre
  have hq' := hbot.subset_futureDomainOfDependence hUl hdatal futureDomainOfDependence_subset hq
  rw [acousticalCone_comp, hpre, mem_preimage, hadd] at hq'
  have hUq := hbot.eqOn_of_subset hUl futureDomainOfDependence_subset hdatal hq
  simp only [hadd] at hUq
  exact ⟨hq', hUq.symm⟩

/-- **The largest development inside the domain of a solution.** Let the data `Ū` on the
`Λ`-invariant open set `S` be `Λ`-periodic, and let `U` be a classical solution, on a `Λ`-invariant
half-space domain `O` containing `{t₀} × S`, which attains the data. Then the domain of dependence
of `{t₀} × S` in `O`, for the sound cones of `U`, is with `U` a development, and it lies above every
development contained in `O`. No periodicity of `U` is assumed: it holds on the domain of dependence
by uniqueness. -/
theorem isGreatest_development_of_subset (hO : IsHalfSpaceDomain t₀ O)
    (hOΛ : ∀ l ∈ Λ, ∀ q ∈ O, (q.1, q.2 + l) ∈ O) (hU : e.IsSolution O U) (hS : IsOpen S)
    (hSΛ : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S) (hSO : {t₀} ×ˢ S ⊆ O)
    (hUbar : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x) (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    e.IsDevelopment t₀ Λ S Ubar
        (futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S)) U ∧
      ∀ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
        (U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
        e.IsDevelopment t₀ Λ S Ubar D U' → D ⊆ O →
        D ⊆ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S) ∧ EqOn U U' D := by
  refine ⟨?_, fun D U' h hDO ↦ ⟨h.subset_futureDomainOfDependence hU hdata hDO,
    (h.eqOn_of_subset hU hDO hdata).symm⟩⟩
  have key (l) (hl : l ∈ Λ) (q) (hq) :=
    add_period_mem_futureDomainOfDependence hO hOΛ hU hS hSΛ hSO hUbar hdata hl (q := q) hq
  exact { isDevelopment_bot hO hU hS hSO hdata with
    add_mem := fun l hl q hq ↦ (key l hl q hq).1
    apply_add := fun l hl q hq ↦ (key l hl q hq).2 }

/-- **A criterion for uniqueness of the maximal development.** Let the data `Ū` on the `Λ`-invariant
open set `S` be `Λ`-periodic. If they extend to a classical solution `U` on the whole half-space
`[t₀, ∞) × ℝⁿ`, then the domain of dependence of `{t₀} × S` in the half-space is with `U` a
development, and every development of the data lies below it. It is therefore the unique maximal
development. No bound on the sound speed or on the velocity of `U` is assumed. -/
theorem isGreatest_development_of_solution (hU : e.IsSolution (Ici t₀ ×ˢ univ) U) (hS : IsOpen S)
    (hSΛ : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S) (hUbar : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x)
    (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    e.IsDevelopment t₀ Λ S Ubar
        (futureDomainOfDependence (e.acousticalCone U) (Ici t₀ ×ˢ univ) ({t₀} ×ˢ S)) U ∧
      ∀ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
        (U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
        e.IsDevelopment t₀ Λ S Ubar D U' →
        D ⊆ futureDomainOfDependence (e.acousticalCone U) (Ici t₀ ×ˢ univ) ({t₀} ×ˢ S) ∧
          EqOn U U' D := by
  obtain ⟨h, hmax⟩ := isGreatest_development_of_subset (isHalfSpaceDomain_Ici_prod_univ t₀)
    (fun _ _ _ hq ↦ ⟨hq.1, mem_univ _⟩) hU hS hSΛ
    (prod_mono (singleton_subset_iff.2 self_mem_Ici) (subset_univ S)) hUbar hdata
  exact ⟨h, fun D U' h' ↦ hmax D U' h' h'.isHalfSpaceDomain.subset⟩

/-- **The largest development in the order of developments.** Under the hypotheses of
`isGreatest_development_of_solution`, the development on the domain of dependence of `{t₀} × S` in
the half-space is the largest element of the developments of the data. By `IsTop.isMax_iff` it is
the only maximal one. -/
theorem Development.isTop_of_solution (hU : e.IsSolution (Ici t₀ ×ˢ univ) U) (hS : IsOpen S)
    (hSΛ : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S) (hUbar : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x)
    (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    IsTop (isGreatest_development_of_solution hU hS hSΛ hUbar hdata).1.toDevelopment := fun d ↦ by
  rw [Development.le_iff_domain_subset, PartialSolution.domain_ofIndicator]
  exact ((isGreatest_development_of_solution hU hS hSΛ hUbar hdata).2 _ _ d.isDevelopment).1

end TauCeti.CompressibleEuler.EquationOfState
