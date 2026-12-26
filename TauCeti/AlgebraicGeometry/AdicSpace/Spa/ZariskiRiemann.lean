/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Composite
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.Topology.Algebra.Valued.Extension
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Continuous.Valued

/-!
# Adic spectra of valued fields as Zariski–Riemann spaces

Let `K` be a field with an ultrametric norm, `𝒪` its valuation ring and `κ` its residue field.
A valuation of `K` is continuous exactly when its valuation subring is contained in `𝒪`: the
elements of norm less than `1` are topologically nilpotent, so no element of norm greater than `1`
can have value at most `1`. By `TauCeti.ValuationSpectrum.composite` such valuations are the
composites of the norm with the valuations of `κ`, so the continuous valuations of `K` form a
closed subspace homeomorphic to `Spv κ`.

If a ring `R` acts on `𝒪`, let `K⁺` be the smallest integrally closed subring of `K` that contains
the image of `R` and the topologically nilpotent elements. The homeomorphism restricts to

```text
ZR(κ/R) ≃ₜ Spa(K, K⁺).
```

Now let `L/K` be an extension of ultrametric normed fields with residue field extension `l/k`, and
let `L⁺` be the integral closure of the image of `𝒪_K` and the topologically nilpotent elements of
`L`. Then `Spa(L, L⁺)`, the canonical compactification of `Spa(L, 𝒪_L)` over `Spa(K, 𝒪_K)`, is
homeomorphic to the Zariski–Riemann space `ZR(l/k)`. In particular it is a Jacobson space. The
single point of `Spa(L, 𝒪_L)` corresponds to the trivial valuation of `l`, so it is closed in
`Spa(L, L⁺)` only when `l` is algebraic over `k`.

## Main definitions

* `TauCeti.ValuationSpectrum.zariskiRiemannHomeomorphSpa`: the homeomorphism
  `ZR(κ/R) ≃ₜ Spa(K, K⁺)`.
* `TauCeti.ValuationSpectrum.zariskiRiemannHomeomorphSpaOfNormedAlgebra`: the homeomorphism
  `ZR(l/k) ≃ₜ Spa(L, L⁺)`.

## Main results

* `TauCeti.ValuationSpectrum.isContinuous_iff_valuationSubring_le`: a valuation of `K` is
  continuous exactly when its valuation subring is contained in `𝒪`.
* `TauCeti.ValuationSpectrum.range_composite_eq_cont`: the continuous valuations of
  `K` are the composites of the norm with valuations of `κ`.
* `TauCeti.ValuationSpectrum.image_composite_zariskiRiemann`: the points of `Spa(K, K⁺)` are the
  composites of the norm with the points of `ZR(κ/R)`.
* `TauCeti.ValuationSpectrum.jacobsonSpace_spa_plusClosure_image`: `Spa(L, L⁺)` is a Jacobson
  space.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Theorem 19.2 and proof of
  Proposition 25.4.
-/

public section

open Topology IsLocalRing TauCeti.Huber

namespace TauCeti.ValuationSpectrum

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **Continuous valuations of an ultrametric normed field.** A point of `Spv K` is continuous
exactly when its valuation subring is contained in the valuation ring of the norm. -/
theorem isContinuous_iff_valuationSubring_le {w : Spv K} :
    w.IsContinuous ↔
      w.valuation.valuationSubring ≤ (NormedField.valuation (K := K)).valuationSubring := by
  refine ⟨fun hw x hx ↦ ?_, fun h ↦ ?_⟩
  · -- the inverse of an element of norm greater than `1` is topologically nilpotent
    rw [Valuation.mem_valuationSubring_iff] at hx ⊢
    by_contra! hx1
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
    have hnil : IsTopologicallyNilpotent x⁻¹ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one <| by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (by simpa [← NNReal.coe_lt_coe] using hx1)
    have hlt := ((isContinuous_def w).mp hw).lt_one_of_isTopologicallyNilpotent hnil
    have := mul_lt_one_of_lt_of_le hlt hx
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one] at this
    exact lt_irrefl _ this
  · -- otherwise `w` is a specialization of the continuous point of the norm
    let x : Spv K := ofValuation (NormedField.valuation (K := K))
    have hx : x.valuation.valuationSubring = (NormedField.valuation (K := K)).valuationSubring :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mp (isEquiv_valuation_ofValuation _)
    exact IsContinuous.of_specializes_of_supp_eq (x := x)
      ((isContinuous_ofValuation_iff _).mpr isContinuous_normedField_valuation)
      (specializes_iff_valuationSubring_le.mpr (hx ▸ h))
      ((Ideal.eq_bot_of_prime w.supp).trans (Ideal.eq_bot_of_prime x.supp).symm)

/-- The continuous valuations of `K` are the composites of the norm with the valuations of the
residue field. -/
theorem range_composite_eq_cont :
    Set.range (composite (NormedField.valuation (K := K)).valuationSubring) = cont K := by
  ext w
  rw [range_composite, Set.mem_ofPred_eq, mem_cont_iff, isContinuous_iff_valuationSubring_le]

/-- The composite of the norm with a valuation of the residue field is continuous. Not `@[simp]`:
`isContinuous_def` rewrites the left side. -/
theorem isContinuous_composite
    (u : Spv (ResidueField (NormedField.valuation (K := K)).valuationSubring)) :
    (composite _ u).IsContinuous :=
  isContinuous_iff_valuationSubring_le.mpr <| by
    rw [valuationSubring_valuation_composite]
    exact ValuationSubring.comapResidue_le

variable (R : Type*) [CommRing R] [Algebra R (NormedField.valuation (K := K)).valuationSubring]
  [Algebra R K] [IsScalarTower R (NormedField.valuation (K := K)).valuationSubring K]

/-- The composites of the norm with the points of `ZR(κ/R)` are the points of `Spa(K, K⁺)`, for
`K⁺` the smallest ring of integral elements containing the image of `R`. -/
theorem image_composite_zariskiRiemann :
    composite (NormedField.valuation (K := K)).valuationSubring '' zariskiRiemann R
        (ResidueField (NormedField.valuation (K := K)).valuationSubring) =
      spa (plusClosure (Set.range (algebraMap R K))) := by
  ext w
  rw [mem_spa_plusClosure_iff, ← mem_cont_iff, ← range_composite_eq_cont,
    Set.forall_mem_range]
  simp_rw [← mem_valuationSubring_iff_vle, ← mem_zariskiRiemann_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Set.mem_range_self u, composite_mem_zariskiRiemann_iff.mpr hu⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    exact ⟨u, composite_mem_zariskiRiemann_iff.mp hu, rfl⟩

/-- **Adic spectra of a valued field are Zariski–Riemann spaces of its residue field.** Let `R`
act on the valuation ring of an ultrametric normed field `K` with residue field `κ`, and let `K⁺`
be the smallest ring of integral elements of `K` containing the image of `R`. Forming the composite
with the norm is a homeomorphism `ZR(κ/R) ≃ₜ Spa(K, K⁺)`. -/
noncomputable def zariskiRiemannHomeomorphSpa :
    zariskiRiemann R (ResidueField (NormedField.valuation (K := K)).valuationSubring) ≃ₜ
      spa (plusClosure (Set.range (algebraMap R K))) :=
  (isClosedEmbedding_composite.isEmbedding.homeomorphImage _).trans
    (.setCongr (image_composite_zariskiRiemann R))

/-- The point of `Spa(K, K⁺)` corresponding to a point of `ZR(κ/R)` is its composite with the
norm. -/
@[simp]
theorem coe_zariskiRiemannHomeomorphSpa
    (u : zariskiRiemann R (ResidueField (NormedField.valuation (K := K)).valuationSubring)) :
    (zariskiRiemannHomeomorphSpa R u : Spv K) = composite _ u.val :=
  (rfl)

end NormedField

section NormedAlgebra

variable (K L : Type*) [NormedField K] [IsUltrametricDist K] [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L]

/-- **The canonical compactification of a valued field extension is a Zariski–Riemann space.** Let
`L/K` be an extension of ultrametric normed fields with residue field extension `l/k`, and let `L⁺`
be the smallest ring of integral elements of `L` containing the valuation ring of `K`. Forming the
composite with the norm of `L` is a homeomorphism `ZR(l/k) ≃ₜ Spa(L, L⁺)`. -/
noncomputable def zariskiRiemannHomeomorphSpaOfNormedAlgebra :
    zariskiRiemann (ResidueField (NormedField.valuation (K := K)).valuationSubring)
        (ResidueField (NormedField.valuation (K := L)).valuationSubring) ≃ₜ
      spa (plusClosure (algebraMap K L ''
        ((NormedField.valuation (K := K)).valuationSubring : Set K))) :=
  (Homeomorph.setCongr (zariskiRiemann_eq_of_surjective residue_surjective).symm).trans <|
    (zariskiRiemannHomeomorphSpa (K := L)
      (NormedField.valuation (K := K)).valuationSubring).trans <|
      .setCongr <| congrArg (fun X ↦ spa (plusClosure X)) <| by
        rw [IsScalarTower.algebraMap_eq _ K L, RingHom.coe_comp, Set.range_comp]
        exact congrArg _ Subtype.range_coe

/-- The point of `Spa(L, L⁺)` corresponding to a point of `ZR(l/k)` is its composite with the norm
of `L`. -/
@[simp]
theorem coe_zariskiRiemannHomeomorphSpaOfNormedAlgebra
    (u : zariskiRiemann (ResidueField (NormedField.valuation (K := K)).valuationSubring)
      (ResidueField (NormedField.valuation (K := L)).valuationSubring)) :
    (zariskiRiemannHomeomorphSpaOfNormedAlgebra K L u : Spv L) = composite _ u.val :=
  (rfl)

/-- **The canonical compactification of a valued field extension is a Jacobson space**: every
nonempty locally closed subset of `Spa(L, L⁺)` contains a closed point. -/
instance jacobsonSpace_spa_plusClosure_image :
    JacobsonSpace (spa (plusClosure (algebraMap K L ''
      ((NormedField.valuation (K := K)).valuationSubring : Set K)))) :=
  .of_isClosedEmbedding (zariskiRiemannHomeomorphSpaOfNormedAlgebra K L).symm.isClosedEmbedding

end NormedAlgebra

end TauCeti.ValuationSpectrum
