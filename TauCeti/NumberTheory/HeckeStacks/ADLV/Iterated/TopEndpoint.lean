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
# The top endpoint stratum of an iterated spherical locus

Let `σ = φ ^ r` be a power of the Witt vector Frobenius, `b ∈ GL_n(W(k)[1/p])`, and
`μ₀, …, μ_{d-1} : Fin n → ℤ` bounds ordered the same way, for example all dominant. The first
lattice of an iterated chain `Λ₀, …, Λ_d` with `Λ_d = bσ(Λ₀)` lies in `X_{≤λ}(b)` for
`λ = Σ μ_i`, and the iterated spherical locus is stratified by the exact relative position of `Λ₀`
and `bσ(Λ₀)`. This file studies the stratum of the top endpoint `λ` itself, the chains whose first
lattice lies in `X_λ(b)` (`TauCeti.ADLV.wittIteratedSphericalLocusTop`).

Over a perfect field `K`, the ring `W(K)` is a discrete valuation ring, and a chain of lattices
whose end points attain the sum of the bounds of its steps is determined by its end points
(`TauCeti.ProjectiveLattice.eq_of_hasRelativePosition_sum`). So every lattice of `X_λ(b)` is the
first lattice of exactly one iterated chain: the convolution fibre over the top endpoint is a single
point. Hence the map to `X_λ(b)` is bijective on perfect field points, the top stratum is nonempty
exactly when `X_λ(b)` is, and the two have the same dimension. Since every lattice of `X_{≤λ}(b)`
over a perfect field is the first lattice of an iterated chain, this gives the lower bound
`dim X_λ(b) ≤ dim X_{≤λ}(b) ≤ dim` of the iterated locus.

## Main definitions

* `TauCeti.ADLV.wittIteratedSphericalLocusTop`: the top endpoint stratum of the iterated locus.
* `TauCeti.ADLV.wittIteratedSphericalLocusTopToSpherical`: its map `(Λ_i) ↦ Λ₀` to `X_λ(b)`.

## Main results

* `TauCeti.ADLV.existsUnique_mem_wittIteratedSphericalLocus_field`: over a perfect field, every
  lattice of `X_λ(b)` is the first lattice of exactly one iterated chain.
* `TauCeti.ADLV.bijective_wittIteratedSphericalLocusTopToSpherical_app_field`: the map from the top
  stratum to `X_λ(b)` is bijective on perfect field points.
* `TauCeti.ADLV.nonempty_wittIteratedSphericalLocusTop_field_iff`: the top stratum has a point over
  a perfect field exactly when `X_λ(b)` has one.
* `TauCeti.ADLV.dimension_wittIteratedSphericalLocusTop`: the top stratum has the dimension of
  `X_λ(b)`.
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

variable (r b μ) in
/-- The *top endpoint stratum* of the iterated spherical locus: the iterated chains `Λ₀, …, Λ_d`
whose first lattice lies in `X_λ(b)` for the sum `λ = Σ μ_i` of the bounds, that is, `Λ₀` and
`Λ_d = bσ(Λ₀)` are in relative position exactly `λ` at every perfect field point. -/
noncomputable def wittIteratedSphericalLocusTop :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittIteratedSphericalLocus r b μ ⊓
    (wittSphericalLocus r b (∑ i, μ i)).preimage (FunctorToTypes.pi.π _ 0)

/-- Unfolds `TauCeti.ADLV.wittIteratedSphericalLocusTop`. -/
theorem mem_wittIteratedSphericalLocusTop
    {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S} :
    Λ ∈ (wittIteratedSphericalLocusTop r b μ).obj S ↔
      Λ ∈ (wittIteratedSphericalLocus r b μ).obj S ∧
        Λ 0 ∈ (wittSphericalLocus r b (∑ i, μ i)).obj S :=
  Iff.rfl

/-- The top endpoint stratum is contained in the iterated spherical locus. -/
theorem wittIteratedSphericalLocusTop_le :
    wittIteratedSphericalLocusTop.{w} r b μ ≤ wittIteratedSphericalLocus r b μ :=
  inf_le_left

variable (r b μ) in
/-- The map from the top endpoint stratum to `X_λ(b)`, for `λ = Σ μ_i`, which sends a chain
`Λ₀, …, Λ_d` to `Λ₀`. -/
noncomputable def wittIteratedSphericalLocusTopToSpherical :
    (wittIteratedSphericalLocusTop.{w, u} r b μ).toFunctor ⟶
      (wittSphericalLocus r b (∑ i, μ i)).toFunctor :=
  Subfunctor.lift ((wittIteratedSphericalLocusTop r b μ).ι ≫ FunctorToTypes.pi.π _ 0) <| by
    rintro S _ ⟨Λ, rfl⟩
    exact (mem_wittIteratedSphericalLocusTop.mp Λ.property).2

/-- The map from the top endpoint stratum to `X_λ(b)` sends a chain to its first lattice. -/
@[simp↓]
theorem coe_wittIteratedSphericalLocusTopToSpherical_app
    (Λ : (wittIteratedSphericalLocusTop r b μ).toFunctor.obj S) :
    ((wittIteratedSphericalLocusTopToSpherical r b μ).app S Λ).val = Λ.val 0 :=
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

/-- Over a perfect field, the map from the top endpoint stratum to `X_λ(b)` is bijective when the
bounds are ordered the same way. -/
theorem bijective_wittIteratedSphericalLocusTopToSpherical_app_field
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    Function.Bijective
      ((wittIteratedSphericalLocusTopToSpherical r b μ).app ⟨CommAlgCat.of k K, hK⟩) := by
  refine ⟨fun Γ Γ' h ↦ Subtype.ext ?_, fun Λ ↦ ?_⟩
  · have h₀ : Γ.val 0 = Γ'.val 0 := by
      rw [← coe_wittIteratedSphericalLocusTopToSpherical_app, h,
        coe_wittIteratedSphericalLocusTopToSpherical_app]
    have hΓ := mem_wittIteratedSphericalLocusTop.mp Γ.property
    exact (existsUnique_mem_wittIteratedSphericalLocus_field hΓ.2 hμ).unique ⟨hΓ.1, rfl⟩
      ⟨(mem_wittIteratedSphericalLocusTop.mp Γ'.property).1, h₀.symm⟩
  · obtain ⟨Γ, hΓ, h₀⟩ := exists_mem_wittIteratedSphericalLocus_field
      (wittSphericalLocus_le_wittBoundedSphericalLocus _ Λ.property)
    exact ⟨⟨Γ, mem_wittIteratedSphericalLocusTop.mpr ⟨hΓ, h₀ ▸ Λ.property⟩⟩, Subtype.ext h₀⟩

/-- **The top endpoint stratum is nonempty when its affine Deligne–Lusztig variety is.** The top
endpoint stratum has a point over a perfect field exactly when `X_λ(b)` has one, for `λ = Σ μ_i`.
The entries of the `μ_i` need not be ordered the same way. -/
theorem nonempty_wittIteratedSphericalLocusTop_field_iff :
    ((wittIteratedSphericalLocusTop r b μ).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty ↔
      ((wittSphericalLocus r b (∑ i, μ i)).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty := by
  refine ⟨fun ⟨_, hΓ⟩ ↦ ⟨_, (mem_wittIteratedSphericalLocusTop.mp hΓ).2⟩, fun ⟨Λ, hΛ⟩ ↦ ?_⟩
  obtain ⟨Γ, hΓ, rfl⟩ :=
    exists_mem_wittIteratedSphericalLocus_field
      (wittSphericalLocus_le_wittBoundedSphericalLocus _ hΛ)
  exact ⟨Γ, mem_wittIteratedSphericalLocusTop.mpr ⟨hΓ, hΛ⟩⟩

end Field

end CommRing

/-! ### Dimension -/

variable [Field k] {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ : Fin d → Fin n → ℤ}

/-- **The dimension of the top endpoint stratum.** When the bounds are ordered the same way, the
top endpoint stratum of the iterated spherical locus has the dimension of `X_λ(b)`, for
`λ = Σ μ_i`: the convolution fibres over it are points. -/
theorem dimension_wittIteratedSphericalLocusTop (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    dimension (wittIteratedSphericalLocusTop.{w, u} r b μ).toFunctor =
      dimension (wittSphericalLocus.{w, u} r b (∑ i, μ i)).toFunctor :=
  dimension_eq_of_bijective _ fun K hK ↦ by
    obtain ⟨K, _, _, _, _, hK, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    exact bijective_wittIteratedSphericalLocusTopToSpherical_app_field hμ

/-- **The lower bound for the dimension of the iterated locus.** The iterated spherical locus has
at least the dimension of `X_{≤λ}(b)`, for `λ = Σ μ_i`, because every point of `X_{≤λ}(b)` over a
perfect field is the first lattice of an iterated chain. In particular, when the bounds are ordered
the same way, it has at least the dimension of `X_λ(b)`, which is that of its top endpoint stratum.
The entries of the `μ_i` need not be ordered the same way. -/
theorem dimension_wittBoundedSphericalLocus_le_dimension_wittIteratedSphericalLocus :
    dimension (wittBoundedSphericalLocus.{w, u} r b (∑ i, μ i)).toFunctor ≤
      dimension (wittIteratedSphericalLocus.{w, u} r b μ).toFunctor := by
  refine dimension_le_iff.2 fun x ↦ ?_
  induction x with | mk K hK Λ =>
  obtain ⟨K, _, _, _, _, hK', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  obtain ⟨Γ, hΓ, h₀⟩ := exists_mem_wittIteratedSphericalLocus_field Λ.property
  refine le_trans (WithBot.coe_le_coe.2 (pointSet.le_trdeg_iff.2 fun L hL y hy ↦ ?_))
    (trdeg_le_dimension (F := (wittIteratedSphericalLocus r b μ).toFunctor)
      (pointSet.mk hK ⟨Γ, hΓ⟩))
  -- The first lattice of a chain `y` over `L` representing `Γ` represents `Λ`.
  obtain ⟨E, hE, φ, ψ, h⟩ := pointSet.mk_eq_mk_iff.1 hy
  have h' := congrArg (fun z ↦ z.val 0) h
  simp only [Subfunctor.toFunctor_map, TypeCat.ofHom_apply, FunctorToTypes.pi_map_apply] at h'
  have hmap : (perfectAlgebraWittLatticeFunctor p n k).map φ (y.val 0) =
      (perfectAlgebraWittLatticeFunctor p n k).map ψ Λ.val := by
    rw [h', h₀]
  have hy₀ : y.val 0 ∈ (wittBoundedSphericalLocus r b (∑ i, μ i)).obj L :=
    isFieldwiseEmbedding_ι_iff.1 (isFieldwiseEmbedding_wittBoundedSphericalLocus_ι b _) hL hE φ _
      (hmap ▸ (wittBoundedSphericalLocus r b (∑ i, μ i)).map ψ Λ.property)
  have hpt : pointSet.mk hK Λ = pointSet.mk hL (⟨y.val 0, hy₀⟩ :
      (wittBoundedSphericalLocus r b (∑ i, μ i)).toFunctor.obj L) :=
    pointSet.mk_eq_mk_iff.2 ⟨E, hE, ψ, φ, Subtype.ext <| by
      simpa only [Subfunctor.toFunctor_map, TypeCat.ofHom_apply] using hmap.symm⟩
  rw [hpt]
  exact pointSet.trdeg_mk_le hL _

end TauCeti.ADLV
