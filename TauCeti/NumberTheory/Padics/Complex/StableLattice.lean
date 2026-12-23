/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.GaloisStable.TraceFiltration
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.Algebra.Module.Lattice.GaloisStable.Filtration
import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants

/-!
# Galois-stable lattices over de Rham-type discrete valuation rings

Let `p` be a prime, `Γ` a group with `j : Γ →* Gal(PadicAlgCl p / ℚ_p)` having open image, and `K_Γ`
the fixed field of its image, a finite extension of `ℚ_p`. Let `R` be a discrete valuation ring with
fraction field `K` and compatible `Γ`-actions, with a `Γ`-equivariant map `θ : R →+* ℂ_p`, a
`Γ`-equivariant section `ι : PadicAlgCl p →+* R` of `θ` over `PadicAlgCl p ⊆ ℂ_p`, and a uniformizer
`t` on which `Γ` acts through the cyclotomic character, as in `B_dR⁺ ⊂ B_dR`. Let `L ⊆ R` be a field
containing `ι(K_Γ)` on which `Γ` acts trivially, and `D` an `L`-vector space.

By the theorem of Tate and Sen, the `Γ`-invariant classes of `K` modulo any `R`-submodule come from
`L` (`TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_fixedField_subset_range`). The general
results on stable lattices therefore apply: a `Γ`-stable lattice `Λ` in `K ⊗[L] D` is determined by
the filtration `F^i = {d | 1 ⊗ d ∈ tⁱ Λ}` it induces on `D`, this filtration is an `L`-form of the
trace filtration of `Λ`, and its dimensions are given by the position of `Λ` relative to the lattice
`R ⊗ D`. For `R = B_dR⁺`, which is not instantiated here, this corresponds to the injectivity of the
Białynicki-Birula map on the points, with values in a finite extension of `ℚ_p`, of a Schubert cell
of the `B_dR⁺`-affine Grassmannian of `GL_n`.

## Main results

* `TauCeti.PadicComplex.forall_smul_mem_iff_span_iUnion_rationalFiltration_eq`: a submodule of
  `K ⊗[L] D` is `Γ`-stable exactly when it is recovered from its filtration.
* `TauCeti.PadicComplex.rationalFiltration_le_rationalFiltration_iff`,
  `TauCeti.PadicComplex.rationalFiltration_inj`: on stable submodules, the filtration reflects
  inclusions and is injective.
* `TauCeti.PadicComplex.traceFiltration_standardLattice_eq_span`: the trace filtration of a stable
  submodule is defined over `L`.
* `TauCeti.PadicComplex.mk_toStandardLattice_mem_traceFiltration_iff`: for a stable submodule, the
  class of `1 ⊗ d` lies in a step of the trace filtration exactly when `d` lies in the same step of
  the filtration of `D`.
* `TauCeti.PadicComplex.finrank_rationalFiltration`: the dimensions of the filtration of a stable
  lattice.
* `TauCeti.PadicComplex.latticeElementaryDivisors_standardLattice_eq_iff`: two stable lattices have
  the same relative position to `R ⊗ D` exactly when their filtrations have the same dimensions.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §3.6, <https://arxiv.org/abs/2208.07195>.
* J. Tate, *p-divisible groups*, Local Fields (Driebergen, 1966), Springer, 1967, §3.
-/

public section

open Module TensorProduct
open scoped Topology

namespace TauCeti.PadicComplex

open _root_.PadicComplex

variable {p : ℕ} [Fact p.Prime] {R K Γ : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Group Γ] [MulSemiringAction Γ R] [MulSemiringAction Γ K]
  [SMulDistribClass Γ R K]
  {L : Type*} [Field L] [Algebra L R] [Algebra L K] [IsScalarTower L R K]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (hj : Set.range j ∈ 𝓝 1)
  (θ : R →+* ℂ_[p]) (hθ_smul : ∀ (g : Γ) (r : R), θ (g • r) = j g • θ r)
  (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
  (hι_smul : ∀ (g : Γ) (a : PadicAlgCl p), g • ι a = ι (j g a))
  (hL : ∀ a ∈ IntermediateField.fixedField j.range, ι a ∈ Set.range (algebraMap L R))
  {t : R} (ht : Irreducible t)
  (ht_smul : ∀ g : Γ, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv : ℤ_[p]) : ℚ_[p])) * t)

include hj hθ_smul hθ_ι hι_smul hL ht ht_smul

variable [SMulCommClass L Γ K] {D : Type*} [AddCommGroup D] [Module L D]
  {ϖ : R} (hϖ : Irreducible ϖ) {Λ Λ' : Submodule R (K ⊗[L] D)}

include hϖ

/-- **Stable submodules and filtrations.** An `R`-submodule of `K ⊗[L] D` is `Γ`-stable exactly when
it is recovered from the filtration it induces on `D`. -/
theorem forall_smul_mem_iff_span_iUnion_rationalFiltration_eq :
    (∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) ↔
      Submodule.span R (⋃ i, (fun d ↦ (algebraMap R K ϖ ^ (-i)) ⊗ₜ[L] d) ''
        (rationalFiltration ϖ Λ i : Set D)) = Λ :=
  TauCeti.forall_smul_mem_iff_span_iUnion_rationalFiltration_eq
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ

/-- If `Λ` is a `Γ`-stable submodule of `K ⊗[L] D`, then `Λ` is contained in `Λ'` exactly when the
filtration of `D` induced by `Λ` is contained in the one induced by `Λ'`. -/
theorem rationalFiltration_le_rationalFiltration_iff (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) :
    rationalFiltration ϖ Λ ≤ rationalFiltration ϖ Λ' ↔ Λ ≤ Λ' :=
  TauCeti.rationalFiltration_le_rationalFiltration_iff
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ hΛ

/-- A `Γ`-stable submodule of `K ⊗[L] D` is determined by the filtration it induces on `D`. -/
theorem rationalFiltration_inj (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ)
    (hΛ' : ∀ (g : Γ), ∀ v ∈ Λ', g • v ∈ Λ') :
    rationalFiltration ϖ Λ = rationalFiltration ϖ Λ' ↔ Λ = Λ' :=
  TauCeti.rationalFiltration_inj
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ hΛ hΛ'

/-- The trace filtration of a `Γ`-stable submodule `Λ` of `K ⊗[L] D` is defined over `L`: its `i`-th
step is spanned by the classes of `1 ⊗ d` for `d` in the `i`-th step of the filtration of `D`
induced by `Λ`. -/
theorem traceFiltration_standardLattice_eq_span (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) (i : ℤ) :
    (standardLattice L R K D).traceFiltration K Λ i =
      Submodule.span (R ⧸ IsLocalRing.maximalIdeal R)
        ((fun d ↦ Submodule.Quotient.mk (toStandardLattice L R K d)) ''
          (rationalFiltration ϖ Λ i : Set D)) :=
  TauCeti.traceFiltration_standardLattice_eq_span
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ hΛ i

/-- For a `Γ`-stable submodule `Λ` of `K ⊗[L] D`, the class of `1 ⊗ d` lies in the `i`-th step of
the trace filtration of `Λ` exactly when `d` lies in the `i`-th step of the filtration of `D`
induced by `Λ`. -/
theorem mk_toStandardLattice_mem_traceFiltration_iff (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) {i : ℤ}
    {d : D} : Submodule.Quotient.mk (toStandardLattice L R K d) ∈
      (standardLattice L R K D).traceFiltration K Λ i ↔ d ∈ rationalFiltration ϖ Λ i :=
  TauCeti.mk_toStandardLattice_mem_traceFiltration_iff
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ hΛ

/-- The dimension of the `i`-th step of the filtration of `D` induced by a `Γ`-stable lattice `Λ` is
the number of elementary divisors of `Λ`, relative to the standard lattice, that are at most
`-i`. -/
theorem finrank_rationalFiltration [FiniteDimensional L D] [Λ.IsFullLattice K]
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) (i : ℤ) :
    finrank L (rationalFiltration ϖ Λ i) =
      (((standardLattice L R K D).latticeElementaryDivisors K Λ).filter (· ≤ -i)).card :=
  TauCeti.finrank_rationalFiltration
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ hΛ i

/-- Two `Γ`-stable lattices in `K ⊗[L] D` have the same elementary divisors relative to the standard
lattice exactly when the filtrations they induce on `D` have the same dimensions. -/
theorem latticeElementaryDivisors_standardLattice_eq_iff [FiniteDimensional L D]
    [Λ.IsFullLattice K] [Λ'.IsFullLattice K] (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ)
    (hΛ' : ∀ (g : Γ), ∀ v ∈ Λ', g • v ∈ Λ') :
    (standardLattice L R K D).latticeElementaryDivisors K Λ =
        (standardLattice L R K D).latticeElementaryDivisors K Λ' ↔
      ∀ i, finrank L (rationalFiltration ϖ Λ i) = finrank L (rationalFiltration ϖ Λ' i) :=
  TauCeti.latticeElementaryDivisors_standardLattice_eq_iff
    (exists_sub_algebraMap_mem_of_fixedField_subset_range j hj
      (fun g r ↦ (algebraMap.smul' g r K).symm) θ hθ_smul ι hθ_ι hι_smul ht ht_smul hL) hϖ hΛ hΛ'

end TauCeti.PadicComplex
