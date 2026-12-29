/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme.AbelianVariety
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

This is the transcendental count of the torsion points. The multiplication formula
`deg [n] = |n|^{2g}` holds over every field
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`), and the structure
`A(Ω)[n] ≅ (ℤ/n)^{2g}` holds for every separably closed extension `Ω` of `K` when `n` is nonzero
in `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod`).

## Main results

* `AbelianVariety.natCard_torsionBy_points_complex`: `#A(ℂ)[n] = |n|^{2g}`.

## References

* D. Mumford, *Abelian Varieties*, §1, for the torsion `(1/n)Λ / Λ ≅ (ℤ/n)^{2g}` of a complex torus
  `ℂᵍ / Λ`.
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
  -- composite typechecks because the adapters are exposed, so that `B.toAbelianVariety` is
  -- `A.baseChange ℂ` definitionally.
  let φ : A.Points ℂ ≃+ Additive (SchemePointTopology.Points (R := ℂ) B.toOver.hom) :=
    (Points.baseChangeEquiv A ℂ ℂ).symm.trans (B.pointsEquiv ℂ)
  exact Nat.card_congr (φ.torsionByCongr n).toEquiv

end TauCeti.AlgebraicGeometry.AbelianVariety
