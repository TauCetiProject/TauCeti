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
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.NormedField
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Adic spectra of valued fields as Zariski–Riemann spaces

Let `K` be a field with an ultrametric norm, `𝒪` its valuation ring and `κ` its residue field.
The continuous valuations of `K` are the composites of the norm with the valuations of `κ`
(`TauCeti.ValuationSpectrum.range_composite_eq_cont`), so they form a closed subspace homeomorphic
to `Spv κ`.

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
  (R : Type*) [CommRing R] [Algebra R (NormedField.valuation (K := K)).valuationSubring]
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
    (zariskiRiemannHomeomorphSpa R u : Spv K) = composite _ u.val := by
  rw [zariskiRiemannHomeomorphSpa, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.homeomorphImage_apply_coe]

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
        rw [IsScalarTower.algebraMap_eq _ K L, RingHom.coe_comp, Set.range_comp,
          Algebra.coe_algebraMap_ofSubsemiring, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq]

/-- The point of `Spa(L, L⁺)` corresponding to a point of `ZR(l/k)` is its composite with the norm
of `L`. -/
@[simp]
theorem coe_zariskiRiemannHomeomorphSpaOfNormedAlgebra
    (u : zariskiRiemann (ResidueField (NormedField.valuation (K := K)).valuationSubring)
      (ResidueField (NormedField.valuation (K := L)).valuationSubring)) :
    (zariskiRiemannHomeomorphSpaOfNormedAlgebra K L u : Spv L) = composite _ u.val := by
  rw [zariskiRiemannHomeomorphSpaOfNormedAlgebra, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.setCongr_apply, coe_zariskiRiemannHomeomorphSpa, Homeomorph.setCongr_apply]

/-- **The canonical compactification of a valued field extension is a Jacobson space**: every
nonempty locally closed subset of `Spa(L, L⁺)` contains a closed point. -/
instance jacobsonSpace_spa_plusClosure_image :
    JacobsonSpace (spa (plusClosure (algebraMap K L ''
      ((NormedField.valuation (K := K)).valuationSubring : Set K)))) :=
  .of_isClosedEmbedding (zariskiRiemannHomeomorphSpaOfNormedAlgebra K L).symm.isClosedEmbedding

end NormedAlgebra

end TauCeti.ValuationSpectrum
