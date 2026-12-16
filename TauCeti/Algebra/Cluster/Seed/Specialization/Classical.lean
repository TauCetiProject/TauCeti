/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra

import TauCeti.Algebra.Cluster.Seed.Laurent.Word

/-!
# Ambient specialization of classical cluster algebras

When a classical seed cluster algebra `s.clusterAlgebra S` lies in its initial chart algebra
`s.chartAlgebra S`, a coefficient ring homomorphism `ψ : R →+* R'` into the base of another
classical seed `t` induces `Seed.specializeClusterAlgebraAmbient`: expand in the chart of `s`,
map coefficients along `ψ`, and evaluate in the chart of `t`. It maps scalars via `ψ`, sends
inverted frozen coordinates to inverted frozen coordinates, and is compatible with composition
via `Seed.specializeChart_specializeClusterAlgebraAmbient`. When a coefficient-system map
`μ : 𝕂 →*₀ 𝕂'` intertwines the scalar maps with `ψ` and carries the reached exchange states of
`s` along matching mutation words to those of `t`, it maps each reached coordinate of `s` to the
corresponding coordinate of `t`
(`Seed.IsMutationWord.specializeClusterAlgebraAmbient_coordinate`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2 and 12, for coefficient specialization of cluster algebras.
-/

public section

namespace TauCeti.Seed

section ClassicalSpecialization

open LaurentRing

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  {𝕂' R' D : Type*} [CommMonoidWithZero 𝕂'] [CommSemiring R'] [Semiring D] [Algebra R' D]
  {c' : CoefficientSystem 𝕂' R'}

/-- Specialize elements of `s.clusterAlgebra S` along `ψ : R →+* R'` by expanding in the initial
chart of `s`, mapping coefficients along `ψ`, and evaluating in the initial chart of `t`. -/
noncomputable def specializeClusterAlgebraAmbient (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) : s.clusterAlgebra S →+* D :=
  (specializeChart ψ s t S).comp (Subalgebra.inclusion hle).toRingHom

/-- `specializeClusterAlgebraAmbient` is `specializeChart` after the inclusion into the chart
algebra. -/
theorem specializeClusterAlgebraAmbient_apply_eq_specializeChart (ψ : R →+* R')
    (s : Seed c row 1 B) (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (x : s.clusterAlgebra S) :
    specializeClusterAlgebraAmbient ψ s t S hle x =
      specializeChart ψ s t S (Subalgebra.inclusion hle x) := by
  rw [specializeClusterAlgebraAmbient, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- Unfolding `specializeClusterAlgebraAmbient`. -/
theorem specializeClusterAlgebraAmbient_apply (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (x : s.clusterAlgebra S) :
    specializeClusterAlgebraAmbient ψ s t S hle x =
      t.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (s.laurentChartExpansion S (Subalgebra.inclusion hle x))) :=
  (specializeClusterAlgebraAmbient_apply_eq_specializeChart ψ s t S hle x).trans
    (specializeChart_apply ψ s t S (Subalgebra.inclusion hle x))

/-- `specializeClusterAlgebraAmbient` acts on ground scalars via `ψ`. -/
@[simp]
theorem specializeClusterAlgebraAmbient_algebraMap (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (r : R) :
    specializeClusterAlgebraAmbient ψ s t S hle (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R' D (ψ r) := by
  rw [specializeClusterAlgebraAmbient_apply_eq_specializeChart, AlgHom.commutes,
    specializeChart_algebraMap]

/-- `specializeClusterAlgebraAmbient` sends the inverse of an initial frozen coordinate of `s` to
the inverse of the corresponding initial frozen coordinate of `t`. -/
theorem specializeClusterAlgebraAmbient_inv_frozen (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S)
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    specializeClusterAlgebraAmbient ψ s t S hle ⟨_, s.inv_frozen_mem_clusterAlgebra S hj⟩ =
      (((t.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) := by
  rw [specializeClusterAlgebraAmbient_apply_eq_specializeChart, Subalgebra.inclusion_mk]
  exact specializeChart_inv_coordinate ψ s t S j.val (hle (s.inv_frozen_mem_clusterAlgebra S hj))

/-- `specializeClusterAlgebraAmbient` maps `s.clusterAlgebra S` into `t.chartAlgebra S`. -/
theorem specializeClusterAlgebraAmbient_mem_chartAlgebra (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (x : s.clusterAlgebra S) :
    specializeClusterAlgebraAmbient ψ s t S hle x ∈ t.chartAlgebra S :=
  (specializeClusterAlgebraAmbient_apply_eq_specializeChart ψ s t S hle x).symm ▸
    specializeChart_mem_chartAlgebra ψ s t S (Subalgebra.inclusion hle x)

/-- Expanding the image under `specializeClusterAlgebraAmbient` in the chart of `t` commutes with
applying `AddMonoidAlgebra.mapRingHom ψ`. -/
@[simp]
theorem laurentChartExpansion_specializeClusterAlgebraAmbient (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (x : s.clusterAlgebra S) :
    t.laurentChartExpansion S
        ⟨specializeClusterAlgebraAmbient ψ s t S hle x,
          specializeClusterAlgebraAmbient_mem_chartAlgebra ψ s t S hle x⟩ =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (s.laurentChartExpansion S (Subalgebra.inclusion hle x)) :=
  (t.laurentChartExpansion_eq_iff S).2 (specializeClusterAlgebraAmbient_apply ψ s t S hle x).symm

/-- Specializing an element of `s.clusterAlgebra S` along `ψ` into `t.chartAlgebra S` and
then along `χ` into `u` agrees with specializing directly along `χ.comp ψ`. -/
theorem specializeChart_specializeClusterAlgebraAmbient
    {𝕂'' R'' D' : Type*} [CommMonoidWithZero 𝕂''] [CommSemiring R''] [Semiring D']
    [Algebra R'' D'] {c'' : CoefficientSystem 𝕂'' R''}
    (ψ : R →+* R') (χ : R' →+* R'') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (u : Seed c'' row 1 D') (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (x : s.clusterAlgebra S) :
    specializeChart χ t u S
        ⟨specializeClusterAlgebraAmbient ψ s t S hle x,
          specializeClusterAlgebraAmbient_mem_chartAlgebra ψ s t S hle x⟩ =
      specializeClusterAlgebraAmbient (χ.comp ψ) s u S hle x := by
  refine (congrArg (specializeChart χ t u S)
    (Subtype.ext (specializeClusterAlgebraAmbient_apply_eq_specializeChart ψ s t S hle x) :
      (⟨specializeClusterAlgebraAmbient ψ s t S hle x,
        specializeClusterAlgebraAmbient_mem_chartAlgebra ψ s t S hle x⟩ : t.chartAlgebra S) =
      ⟨specializeChart ψ s t S (Subalgebra.inclusion hle x),
        specializeChart_mem_chartAlgebra ψ s t S (Subalgebra.inclusion hle x)⟩)).trans ?_
  rw [specializeChart_specializeChart, specializeClusterAlgebraAmbient_apply_eq_specializeChart]

/-- Along matching mutation words, `specializeClusterAlgebraAmbient` maps each coordinate of `s₀`
to the corresponding coordinate of `t₀` whenever the scalar maps commute and the reached states are
preserved. -/
theorem IsMutationWord.specializeClusterAlgebraAmbient_coordinate
    {s₀ : Seed c row 1 B} {t₀ : Seed c' row 1 D}
    (ψ : R →+* R') (μ : 𝕂 →*₀ 𝕂')
    (hscalar : ψ.toMonoidWithZeroHom.comp c.toScalar = c'.toScalar.comp μ)
    (hstate : ∀ {w' : List K} {s₁ : Seed c row 1 B} {t₁ : Seed c' row 1 D},
      s₀.IsMutationWord w' s₁ → t₀.IsMutationWord w' t₁ → s₁.state.map μ = t₁.state)
    (S : Set {i : I // i ∉ Set.range row}) (hle : s₀.clusterAlgebra S ≤ s₀.chartAlgebra S)
    {w : List K} {s₁ : Seed c row 1 B} {t₁ : Seed c' row 1 D}
    (hw_s : s₀.IsMutationWord w s₁) (hw_t : t₀.IsMutationWord w t₁) (i : I) :
    specializeClusterAlgebraAmbient ψ s₀ t₀ S hle
        ⟨(s₁.chart.monomial (Finsupp.single i 1) : B),
          coordinate_mem_clusterAlgebra hw_s.reachable S i⟩ =
      (t₁.chart.monomial (Finsupp.single i 1) : D) :=
  (specializeClusterAlgebraAmbient_apply ψ s₀ t₀ S hle _).trans
    (hw_s.laurentChart_mapRingHom_coordinate ψ μ hscalar hstate
      (fun _ _ hw' j ↦ s₀.laurentChartExpansion S
        (Subalgebra.inclusion hle ⟨_, coordinate_mem_clusterAlgebra hw'.reachable S j⟩))
      (fun _ _ _ _ ↦ s₀.laurentChart_laurentChartExpansion S _) hw_t i)

end ClassicalSpecialization

end TauCeti.Seed
