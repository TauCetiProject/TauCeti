/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iterated.Basic
import TauCeti.RingTheory.AffineGrassmannian.Lattice.TopChain
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# The top endpoint stratum of an iterated spherical locus

Let `σ = φ ^ r` be a power of the Witt vector Frobenius, `b ∈ GL_n(W(k)[1/p])`, and
`μ₀, …, μ_{d-1} : Fin n → ℤ` bounds ordered the same way, for example all dominant. The first
lattice of an iterated chain `Λ₀, …, Λ_d` with `Λ_d = bσ(Λ₀)` lies in `X_{≤ Σ μ_i}(b)`, and the
iterated spherical locus is stratified by the exact relative position `ν` of `Λ₀` and `bσ(Λ₀)`
(`TauCeti.ADLV.wittIteratedSphericalLocusStratum`). This file studies the stratum of the top
endpoint `ν = Σ μ_i`.

Over a perfect field `K`, the ring `W(K)` is a discrete valuation ring, and a chain of lattices
whose end points attain the sum of the bounds of its steps is determined by its end points
(`TauCeti.ProjectiveLattice.eq_of_hasRelativePosition_sum`). So every lattice of `X_λ(b)`, for
`λ = Σ μ_i`, is the first lattice of exactly one iterated chain: the convolution fibre over every
perfect field point of `X_λ(b)` is a single point. Hence the map from the top stratum to `X_λ(b)`
is bijective on perfect field points, and the two have the same dimension. For a smaller endpoint
`ν` the fibres can be larger, but every lattice of `X_{≤λ}(b)` over a perfect field is still the
first lattice of an iterated chain. So there is the lower bound `dim X_λ(b) ≤ dim X_{≤λ}(b) ≤ dim`
of the iterated locus.

## Main results

* `TauCeti.ADLV.existsUnique_mem_wittIteratedSphericalLocus_field`: over a perfect field, every
  lattice of `X_λ(b)`, for `λ = Σ μ_i`, is the first lattice of exactly one iterated chain.
* `TauCeti.ADLV.bijective_wittIteratedSphericalLocusStratumToSpherical_app_field`: the map from the
  top stratum to `X_λ(b)` is bijective on perfect field points.
* `TauCeti.ADLV.dimension_wittIteratedSphericalLocusStratum_sum`: the top stratum has the dimension
  of `X_λ(b)`.
* `TauCeti.ADLV.dimension_wittBoundedSphericalLocus_le_dimension_wittIteratedSphericalLocus`: the
  iterated locus has at least the dimension of `X_{≤λ}(b)`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory TauCeti.FunctorOfPoints.Perfect TauCeti.CommAlgCat

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} {n r d : ℕ}

local notation "𝕎" => WittVector p

section CommRing

variable [CommRing k] {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ : Fin d → Fin n → ℤ}

section Field

variable {K : Type w} [Field K] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- **The convolution fibre over the top endpoint is a point.** Over a perfect field, when the
bounds are ordered the same way, every lattice in `X_λ(b)` for `λ = Σ μ_i` is the first lattice of
exactly one iterated chain with bounds `μ_i`. -/
theorem existsUnique_mem_wittIteratedSphericalLocus_field
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))}
    (hΛ : Λ ∈ (wittSphericalLocus r b (∑ i, μ i)).obj ⟨CommAlgCat.of k K, hK⟩)
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    ∃! Γ : Fin (d + 1) → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
        (Fin n → Localization.Away (p : 𝕎 K)),
      Γ ∈ (wittIteratedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ∧ Γ 0 = Λ := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hK.natCast_eq_zero
  have : PerfectRing K p := hK.perfectRing
  obtain ⟨Γ, hΓ, h₀⟩ :=
    exists_mem_wittIteratedSphericalLocus_field
      (wittSphericalLocus_le_wittBoundedSphericalLocus _ hΛ)
  refine ⟨Γ, ⟨hΓ, h₀⟩, fun Γ' ⟨hΓ', h₀'⟩ ↦ ?_⟩
  obtain ⟨hstep, hlast⟩ := mem_wittIteratedSphericalLocus.mp hΓ
  obtain ⟨hstep', hlast'⟩ := mem_wittIteratedSphericalLocus.mp hΓ'
  -- Over the discrete valuation ring `W(K)`, both chains join `Λ` to `bσ(Λ)`, which attain the sum
  -- of the bounds.
  refine eq_of_hasRelativePosition_sum (Γ := Γ') (Γ' := Γ)
    (fun i ↦ (hasWittRelativePositionLE_iff_hasRelativePositionLE (K := K)).mp (hstep' i))
    (fun i ↦ (hasWittRelativePositionLE_iff_hasRelativePositionLE (K := K)).mp (hstep i))
    (h₀'.trans h₀.symm) ?_ (WittVector.irreducible p) hμ ?_
  · rw [← hlast, ← hlast', h₀, h₀']
  · rw [← hlast', h₀']
    exact mem_wittSphericalLocus_field_iff.mp hΛ

/-- Over a perfect field, the map from the top endpoint stratum to `X_λ(b)`, for `λ = Σ μ_i`, is
bijective when the bounds are ordered the same way. -/
theorem bijective_wittIteratedSphericalLocusStratumToSpherical_app_field
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    Function.Bijective ((wittIteratedSphericalLocusStratumToSpherical r b μ (∑ i, μ i)).app
      ⟨CommAlgCat.of k K, hK⟩) := by
  refine ⟨fun Γ Γ' h ↦ Subtype.ext ?_,
    surjective_wittIteratedSphericalLocusStratumToSpherical_app_field (.refl _)⟩
  have h₀ : Γ.val 0 = Γ'.val 0 := by
    rw [← coe_wittIteratedSphericalLocusStratumToSpherical_app, h,
      coe_wittIteratedSphericalLocusStratumToSpherical_app]
  have hΓ := mem_wittIteratedSphericalLocusStratum.mp Γ.property
  exact (existsUnique_mem_wittIteratedSphericalLocus_field hΓ.2 hμ).unique ⟨hΓ.1, rfl⟩
    ⟨(mem_wittIteratedSphericalLocusStratum.mp Γ'.property).1, h₀.symm⟩

end Field

end CommRing

/-! ### Dimension -/

variable [Field k] {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ : Fin d → Fin n → ℤ}

/-- **The dimension of the top endpoint stratum.** When the bounds are ordered the same way, the
top endpoint stratum of the iterated spherical locus has the dimension of `X_λ(b)`, for
`λ = Σ μ_i`: the convolution fibres over it are points. -/
theorem dimension_wittIteratedSphericalLocusStratum_sum
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    dimension (wittIteratedSphericalLocusStratum.{w, u} r b μ (∑ i, μ i)).toFunctor =
      dimension (wittSphericalLocus.{w, u} r b (∑ i, μ i)).toFunctor :=
  dimension_eq_of_bijective _ fun K hK ↦ by
    obtain ⟨K, _, _, _, _, hK, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    exact bijective_wittIteratedSphericalLocusStratumToSpherical_app_field hμ

/-- **The lower bound for the dimension of the iterated locus.** The iterated spherical locus has
at least the dimension of `X_{≤λ}(b)`, for `λ = Σ μ_i`, because every point of `X_{≤λ}(b)` over a
perfect field is the first lattice of an iterated chain. In particular, when the bounds are ordered
the same way, it has at least the dimension of `X_λ(b)`, which is that of its top endpoint stratum.
The entries of the `μ_i` need not be ordered the same way. -/
theorem dimension_wittBoundedSphericalLocus_le_dimension_wittIteratedSphericalLocus :
    dimension (wittBoundedSphericalLocus.{w, u} r b (∑ i, μ i)).toFunctor ≤
      dimension (wittIteratedSphericalLocus.{w, u} r b μ).toFunctor := by
  refine (isFieldwiseEmbedding_wittBoundedSphericalLocus_ι b _).dimension_le_of_range_subset
    ((wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0) ?_
  rintro _ ⟨x, rfl⟩
  induction x with | mk K hK Λ =>
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  obtain ⟨Γ, hΓ, h₀⟩ := exists_mem_wittIteratedSphericalLocus_field Λ.property
  refine ⟨pointSet.mk hK ⟨Γ, hΓ⟩, ?_⟩
  rw [pointSet.map_mk, pointSet.map_mk, NatTrans.comp_app, types_comp_apply,
    FunctorToTypes.pi.π_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply, Subfunctor.ι_app,
    TypeCat.ofHom_apply]
  exact congrArg (pointSet.mk hK) h₀

end TauCeti.ADLV
