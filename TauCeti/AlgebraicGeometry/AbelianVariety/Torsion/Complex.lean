/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Count
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme

/-!
# Torsion of abelian varieties over subfields of `ℂ`

Let `A` be an abelian variety of dimension `g` over a field `K` together with an embedding
`K → ℂ` (an instance `[Algebra K ℂ]`), for instance a number field, `ℝ` or `ℂ` itself. The base
change `A_ℂ` is uniformised by `ℂᵍ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization_of_smoothOfRelativeDimension`):
its complex points form the torus `ℂᵍ / Λ` for a full lattice `Λ` of rank `2g`, whose points
killed by a nonzero integer `n` are `(1/n)Λ / Λ ≅ (ℤ/n)^{2g}`
(`TauCeti.SchemePointTopology.IsUniformization.natCard_torsionBy`). Hence `A(ℂ)[n]` has `|n|^{2g}`
elements.

In characteristic zero multiplication by a nonzero `n` is étale, so the number of its kernel points
over the separably closed field `ℂ` is its degree
(`AbelianVariety.natCard_torsionBy_geometricPoints`). This gives the multiplication formula
`deg [n] = |n|^{2g}` over `K`, with `0⁰ = 1` in dimension zero. Its consequences are the
classical structure of the torsion: `A(Ω)[n] ≅ (ℤ/n)^{2g}` for `n ≠ 0` and every separably closed
extension `Ω` of `K`, such as `K^sep` or `ℂ`, and the Tate module `T_ℓ A` has rank `2g` at every
prime `ℓ`.

The formula holds over every field; the proof here is transcendental and covers only fields
embedding in `ℂ`. In dimension one with an ample class, see
`AbelianVariety.deg_mulBy_of_dim_eq_one_of_isAmple`, valid in every characteristic.

## Main results

* `AbelianVariety.natCard_torsionBy_points_complex`: `#A(ℂ)[n] = |n|^{2g}`.
* `AbelianVariety.deg_mulBy_of_dim_eq`: `deg [n] = |n|^{2g}`.
* `AbelianVariety.nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod`: `A(Ω)[n]` is isomorphic to
  `(ℤ/n)^{2g}` for `n ≠ 0` and every separably closed extension `Ω` of `K`.
* `AbelianVariety.finrank_tateModule`: the Tate module `T_ℓ A` has rank `2g`.

## References

* D. Mumford, *Abelian Varieties*, §1, for the torsion `(1/n)Λ / Λ ≅ (ℤ/n)^{2g}` of a complex torus
  `ℂᵍ / Λ`.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 7.3, for the passage from the degree of
  `[n]` to the structure of the torsion.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K) {g : ℕ}

/-- **The complex torsion points of an abelian variety.** If `A` has dimension `g` over a subfield
`K` of `ℂ`, then for every integer `n` the group `A(ℂ)[n]` of complex points killed by `n` has
`Nat.card` equal to `|n|^{2g}`. For `n ≠ 0` this is the number of such points; for `n = 0` it says
that `A(ℂ)` is infinite unless `g = 0`. -/
theorem natCard_torsionBy_points_complex (hg : A.dim = g) (n : ℤ) :
    Nat.card (AddSubgroup.torsionBy (A.Points ℂ) n) = n.natAbs ^ (2 * g) := by
  -- The base change `B` of `A` to `ℂ` is an abelian scheme over `Spec ℂ` of relative dimension
  -- `g`, hence uniformised by `ℂᵍ`.
  have : SmoothOfRelativeDimension g A.toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ hg
  let B := AbelianScheme.ofAbelianVariety (A.baseChange ℂ)
  have : SmoothOfRelativeDimension g (A.baseChange ℂ).toOver.hom := by
    rw [baseChange_toOver]
    -- The structure morphism of `(Over.pullback f).obj X` is `pullback.snd X.hom f`
    -- (`Over.pullback_obj_hom`, which does not rewrite inside this instance).
    exact inferInstanceAs (SmoothOfRelativeDimension g
      (Limits.pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))))
  have : SmoothOfRelativeDimension g B.toOver.hom := by
    rwa [AbelianScheme.ofAbelianVariety_toOver]
  have : IsCommMonObj B.toOver := B.toAbelianVariety.isCommMonObj
  obtain ⟨e, he⟩ := B.exists_isUniformization_of_smoothOfRelativeDimension g
  have h := he.natCard_torsionBy n
  rw [finrank_fin_fun] at h
  rw [← h]
  -- The complex points of `A` are those of its base change, which are the points of `B`. The
  -- composite typechecks because the exposed adapter `AbelianScheme.ofAbelianVariety` keeps
  -- `toOver` and `grpObj` of `A.baseChange ℂ` definitionally, so the morphisms to
  -- `(A.baseChange ℂ).toOver` with their group law are those to `B.toOver`.
  let φ : A.Points ℂ ≃+ Additive (SchemePointTopology.Points (R := ℂ) B.toOver.hom) :=
    (Points.baseChangeEquiv A ℂ ℂ).symm.trans
      (SchemePointTopology.overHomMulEquiv ℂ B.toOver).toAdditive
  exact Nat.card_congr (φ.torsionByCongr n).toEquiv

/-- **The degree of multiplication by `n`** on an abelian variety of dimension `g` over a subfield
of `ℂ` is `|n|^{2g}`, with `0⁰ = 1` in dimension zero. -/
theorem deg_mulBy_of_dim_eq (hg : A.dim = g) (n : ℤ) :
    deg (mulBy A n) = n.natAbs ^ (2 * g) := by
  have : CharZero K := (algebraMap K ℂ).charZero
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mulBy_zero, deg_one, hg, Int.natAbs_zero]
    rcases eq_or_ne g 0 with rfl | hg₀
    · simp
    · simp [hg₀]
  -- The degree counts the `n`-torsion over the separably closed field `ℂ`.
  rw [← A.natCard_torsionBy_geometricPoints ℂ (by exact_mod_cast hn),
    A.natCard_torsionBy_points_complex hg n]

/-- **The geometric torsion of an abelian variety over a subfield of `ℂ`.** If `A` has dimension
`g`, then for every separably closed extension `Ω` of `K`, such as `K^sep` or `ℂ`, and every
nonzero natural number `n`, the group `A(Ω)[n]` is isomorphic to `(ℤ/n)^{2g}`. -/
theorem nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod (Ω : Type) [Field Ω] [Algebra K Ω]
    [IsSepClosed Ω] (hg : A.dim = g) {n : ℕ} (hn : n ≠ 0) :
    Nonempty (AddSubgroup.torsionBy (A.Points Ω) (n : ℤ) ≃+ (Fin (2 * g) → ZMod n)) := by
  have : CharZero K := (algebraMap K ℂ).charZero
  rw [A.nonempty_torsionBy_addEquiv_iff_deg_mulBy Ω (by exact_mod_cast hn)]
  intro d _
  rw [A.deg_mulBy_of_dim_eq hg, Int.natAbs_natCast]

/-- **The rank of the Tate module.** At every prime `ℓ`, the `ℓ`-adic Tate module of an abelian
variety of dimension `g` over a subfield of `ℂ` has rank `2g` over `ℤ_ℓ`. -/
theorem finrank_tateModule (hg : A.dim = g) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    finrank ℤ_[ℓ] (A.tateModule ℓ) = 2 * g := by
  have : CharZero K := (algebraMap K ℂ).charZero
  have h := A.pow_finrank_tateModule (ℓ := ℓ) (by exact_mod_cast hℓ.out.ne_zero)
  rw [A.deg_mulBy_of_dim_eq hg, Int.natAbs_natCast] at h
  exact Nat.pow_right_injective hℓ.out.two_le h

end TauCeti.AlgebraicGeometry.AbelianVariety
