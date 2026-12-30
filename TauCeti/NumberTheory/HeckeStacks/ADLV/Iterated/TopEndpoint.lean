/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iterated.Basic
import TauCeti.RingTheory.AffineGrassmannian.Lattice.TopChain

/-!
# The endpoint strata of an iterated spherical locus, and the top one

Let `σ = φ ^ r` be a power of the Witt vector Frobenius, `b ∈ GL_n(W(k)[1/p])`, and
`μ₀, …, μ_{d-1} : Fin n → ℤ` bounds ordered the same way, for example all dominant. The first
lattice of an iterated chain `Λ₀, …, Λ_d` with `Λ_d = bσ(Λ₀)` lies in `X_{≤ Σ μ_i}(b)`, and the
iterated spherical locus is stratified by the exact relative position `ν` of `Λ₀` and `bσ(Λ₀)`. The
stratum of the endpoint `ν` consists of the chains whose first lattice lies in `X_ν(b)`
(`TauCeti.ADLV.wittIteratedSphericalLocusStratum`). This file defines these strata and studies the
stratum of the top endpoint `ν = Σ μ_i`.

Over a perfect field `K`, the ring `W(K)` is a discrete valuation ring, and a chain of lattices
whose end points attain the sum of the bounds of its steps is determined by its end points
(`TauCeti.ProjectiveLattice.eq_of_hasRelativePosition_sum`). So every lattice of `X_λ(b)`, for
`λ = Σ μ_i`, is the first lattice of exactly one iterated chain: the convolution fibre over every
perfect field point of `X_λ(b)` is a single point. Hence the map from the top stratum to `X_λ(b)`
is bijective on perfect field points, and the two have the same dimension. For a smaller endpoint
`ν` the fibres can be larger, but every lattice of `X_{≤λ}(b)` over a perfect field is still the
first lattice of an iterated chain. So the stratum of `ν` is nonempty exactly when `X_ν(b)` is, and
there is the lower bound `dim X_λ(b) ≤ dim X_{≤λ}(b) ≤ dim` of the iterated locus.

## Main definitions

* `TauCeti.ADLV.wittIteratedSphericalLocusStratum`: the stratum of an endpoint `ν` of the iterated
  locus.
* `TauCeti.ADLV.wittIteratedSphericalLocusStratumToSpherical`: its map `(Λ_i) ↦ Λ₀` to `X_ν(b)`.

## Main results

* `TauCeti.ADLV.existsUnique_mem_wittIteratedSphericalLocus_field`: over a perfect field, every
  lattice of `X_λ(b)`, for `λ = Σ μ_i`, is the first lattice of exactly one iterated chain.
* `TauCeti.ADLV.bijective_wittIteratedSphericalLocusStratumToSpherical_app_field`: the map from the
  top stratum to `X_λ(b)` is bijective on perfect field points.
* `TauCeti.ADLV.nonempty_wittIteratedSphericalLocusStratum_field_iff`: for `ν` majorized by
  `Σ μ_i`, the stratum of `ν` has a point over a perfect field exactly when `X_ν(b)` has one.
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

variable [CommRing k] {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
  {b : GL (Fin n) (Localization.Away (p : WittVector p k))} {μ : Fin d → Fin n → ℤ}
  {ν : Fin n → ℤ}

variable (r b μ ν) in
/-- The *stratum of the endpoint `ν`* of the iterated spherical locus: the iterated chains
`Λ₀, …, Λ_d` whose first lattice lies in `X_ν(b)`, that is, `Λ₀` and `Λ_d = bσ(Λ₀)` are in relative
position exactly `ν` at every perfect field point. -/
noncomputable def wittIteratedSphericalLocusStratum :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittIteratedSphericalLocus r b μ ⊓
    (wittSphericalLocus r b ν).preimage (FunctorToTypes.pi.π _ 0)

/-- Unfolds `TauCeti.ADLV.wittIteratedSphericalLocusStratum`. -/
@[simp↓]
theorem mem_wittIteratedSphericalLocusStratum
    {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S} :
    Λ ∈ (wittIteratedSphericalLocusStratum r b μ ν).obj S ↔
      Λ ∈ (wittIteratedSphericalLocus r b μ).obj S ∧ Λ 0 ∈ (wittSphericalLocus r b ν).obj S :=
  Iff.rfl

/-- Each endpoint stratum is contained in the iterated spherical locus. -/
theorem wittIteratedSphericalLocusStratum_le :
    wittIteratedSphericalLocusStratum.{w} r b μ ν ≤ wittIteratedSphericalLocus r b μ :=
  inf_le_left

variable (r b μ ν) in
/-- The map from the stratum of the endpoint `ν` to `X_ν(b)`, which sends a chain `Λ₀, …, Λ_d` to
`Λ₀`. -/
noncomputable def wittIteratedSphericalLocusStratumToSpherical :
    (wittIteratedSphericalLocusStratum.{w, u} r b μ ν).toFunctor ⟶
      (wittSphericalLocus r b ν).toFunctor :=
  Subfunctor.lift ((wittIteratedSphericalLocusStratum r b μ ν).ι ≫ FunctorToTypes.pi.π _ 0) <| by
    rintro S _ ⟨Λ, rfl⟩
    exact (mem_wittIteratedSphericalLocusStratum.mp Λ.property).2

/-- The map from an endpoint stratum to `X_ν(b)` followed by the inclusion into the affine
Grassmannian is the projection to the first lattice. -/
@[reassoc (attr := simp)]
theorem wittIteratedSphericalLocusStratumToSpherical_comp_ι :
    wittIteratedSphericalLocusStratumToSpherical.{w} r b μ ν ≫ Subfunctor.ι _ =
      (wittIteratedSphericalLocusStratum r b μ ν).ι ≫ FunctorToTypes.pi.π _ 0 :=
  Subfunctor.lift_ι _ _

/-- The map from an endpoint stratum to `X_ν(b)` sends a chain to its first lattice. -/
@[simp↓]
theorem coe_wittIteratedSphericalLocusStratumToSpherical_app
    (Λ : (wittIteratedSphericalLocusStratum r b μ ν).toFunctor.obj S) :
    ((wittIteratedSphericalLocusStratumToSpherical r b μ ν).app S Λ).val = Λ.val 0 :=
  (rfl)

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
  refine ⟨fun Γ Γ' h ↦ Subtype.ext ?_, fun Λ ↦ ?_⟩
  · have h₀ : Γ.val 0 = Γ'.val 0 := by
      rw [← coe_wittIteratedSphericalLocusStratumToSpherical_app, h,
        coe_wittIteratedSphericalLocusStratumToSpherical_app]
    have hΓ := mem_wittIteratedSphericalLocusStratum.mp Γ.property
    exact (existsUnique_mem_wittIteratedSphericalLocus_field hΓ.2 hμ).unique ⟨hΓ.1, rfl⟩
      ⟨(mem_wittIteratedSphericalLocusStratum.mp Γ'.property).1, h₀.symm⟩
  · obtain ⟨Γ, hΓ, h₀⟩ := exists_mem_wittIteratedSphericalLocus_field
      (wittSphericalLocus_le_wittBoundedSphericalLocus _ Λ.property)
    exact ⟨⟨Γ, mem_wittIteratedSphericalLocusStratum.mpr ⟨hΓ, h₀ ▸ Λ.property⟩⟩, Subtype.ext h₀⟩

/-- **An endpoint stratum is nonempty when its affine Deligne–Lusztig variety is.** For `ν`
majorized by `Σ μ_i`, the stratum of the endpoint `ν` has a point over a perfect field exactly when
`X_ν(b)` has one. This includes the top endpoint `ν = Σ μ_i`. The entries of the `μ_i` need not be
ordered the same way. -/
theorem nonempty_wittIteratedSphericalLocusStratum_field_iff (hν : Majorizes ν (∑ i, μ i)) :
    ((wittIteratedSphericalLocusStratum r b μ ν).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty ↔
      ((wittSphericalLocus r b ν).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty := by
  refine ⟨fun ⟨_, hΓ⟩ ↦ ⟨_, (mem_wittIteratedSphericalLocusStratum.mp hΓ).2⟩, fun ⟨Λ, hΛ⟩ ↦ ?_⟩
  obtain ⟨Γ, hΓ, rfl⟩ := exists_mem_wittIteratedSphericalLocus_field
    (wittBoundedSphericalLocus_mono hν _ (wittSphericalLocus_le_wittBoundedSphericalLocus _ hΛ))
  exact ⟨Γ, mem_wittIteratedSphericalLocusStratum.mpr ⟨hΓ, hΛ⟩⟩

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
  refine dimension_toFunctor_le_of_subset_range
    (isFieldwiseEmbedding_wittBoundedSphericalLocus_ι b _)
    ((wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0) fun K hK Λ hΛ ↦ ?_
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  obtain ⟨Γ, hΓ, h₀⟩ := exists_mem_wittIteratedSphericalLocus_field hΛ
  exact ⟨⟨Γ, hΓ⟩, h₀⟩

end TauCeti.ADLV
