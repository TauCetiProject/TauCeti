/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Hom
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.FiniteFlat
import TauCeti.CategoryTheory.EqToHom

/-!
# The `p`-divisible group `μ_{p^∞}`

For a scheme `S` and `p ≥ 1`, the groups `μ_{p^v}` of `p^v`-th roots of unity over `S`, with the
inclusions `μ_{p^v} ⟶ μ_{p^{v+1}}`, form a Barsotti–Tate group `μ_{p^∞}` of height `1`
(`TauCeti.AlgebraicGeometry.BarsottiTate.muPInfty`): the level `μ_{p^v}` is finite locally free of
rank `p^v`, and it is the `p^v`-torsion of `μ_{p^{v+1}}`, the kernel of `ζ ↦ ζ^{p^v}`. Nothing is
assumed about `S`; in particular `p` need not be invertible on `S`. Its formation commutes with
base change (`TauCeti.AlgebraicGeometry.BarsottiTate.muPInftyBaseChangeIso`).

Together with the constant tower `ℚ_p/ℤ_p`, it is one of the two standard examples of a
`p`-divisible group of height `1`.

## Main declarations

* `TauCeti.AlgebraicGeometry.BarsottiTate.muPInfty S p`: the Barsotti–Tate group `μ_{p^∞}` of
  height `1` over `S`, with levels `muPInfty_level` and transitions `muPInfty_transition_hom`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.muPInftyBaseChangeIso`: the base change of `μ_{p^∞}`
  along `S' ⟶ S` is `μ_{p^∞}` over `S'`.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.1.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj
open TauCeti.GroupScheme

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable (S : Scheme.{u}) (p : ℕ) [NeZero p]

/-- **The `p`-divisible group `μ_{p^∞}`** over `S`: the Barsotti–Tate group of height `1` whose
level `v` is the group scheme `μ_{p^v}` of `p^v`-th roots of unity, with the inclusions
`μ_{p^v} ⟶ μ_{p^{v+1}}` as transitions. The definition is exposed so that its levels and
transitions are `μ_{p^v}` and the inclusions without transport (`muPInfty_level`,
`muPInfty_transition_hom`). -/
@[expose]
noncomputable def muPInfty : BarsottiTate S p 1 where
  level v := FiniteFlatCommGroupScheme.mu S (p ^ v)
  transition v := FiniteFlatCommGroupScheme.homMk (muInclusion S (pow_dvd_pow p v.le_succ))
  finrank_level v s := by
    rw [FiniteFlatCommGroupScheme.finrank_structureMap_mu, Nat.one_mul]
  isPullback_transition v := by
    -- `μ_{p^v}` is the `p^v`-torsion of `μ_{p^{v+1}}`
    rw [← Nat.cast_pow, zpow_natCast]
    exact isPullback_muInclusion S (pow_dvd_pow p v.le_succ)

/-- The level `v` of `μ_{p^∞}` is `μ_{p^v}`. -/
@[simp]
theorem muPInfty_level (v : ℕ) :
    (muPInfty S p).level v = FiniteFlatCommGroupScheme.mu S (p ^ v) :=
  (rfl)

/-- The transition `μ_{p^v} ⟶ μ_{p^{v+1}}` of `μ_{p^∞}` is the inclusion. -/
theorem muPInfty_transition_hom (v : ℕ) :
    ((muPInfty S p).transition v).hom = muInclusion S (pow_dvd_pow p v.le_succ) :=
  (rfl)

variable {S}

/-- **The formation of `μ_{p^∞}` commutes with base change**: the base change of `μ_{p^∞}` along
`f : S' ⟶ S` is `μ_{p^∞}` over `S'`, levelwise by the base change of `μ_{p^v}`. -/
noncomputable def muPInftyBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (muPInfty S p).baseChange f ≅ muPInfty S' p :=
  isoMk (fun v ↦ FiniteFlatCommGroupScheme.diagonalizableBaseChangeIso (ULift.{u} (ZMod (p ^ v))) f)
    fun v ↦ by
      -- the base-changed inclusion is the base change of the inclusion, up to the identifications
      -- `grpMk_baseChange` of the levels
      apply FiniteFlatCommGroupScheme.hom_ext
      rw [FiniteFlatCommGroupScheme.comp_hom, FiniteFlatCommGroupScheme.comp_hom,
        baseChange_transition, FiniteFlatCommGroupScheme.baseChangeFunctor_map_hom,
        FiniteFlatCommGroupScheme.diagonalizableBaseChangeIso_hom_hom,
        FiniteFlatCommGroupScheme.diagonalizableBaseChangeIso_hom_hom]
      have w := (TauCeti.eqToHom_conjugate_square
        ((FiniteFlatCommGroupScheme.mu S (p ^ v)).grpMk_baseChange f)
        ((FiniteFlatCommGroupScheme.mu S (p ^ (v + 1))).grpMk_baseChange f) rfl rfl _ _ _ _).2
          (mapGrp_map_muInclusion_comp_diagonalizableBaseChangeIso_hom S f
            (pow_dvd_pow p v.le_succ))
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at w
      exact w

/-- The level `v` of `muPInftyBaseChangeIso` is the base change of `μ_{p^v}`. -/
@[simp]
theorem muPInftyBaseChangeIso_hom_level {S' : Scheme.{u}} (f : S' ⟶ S) (v : ℕ) :
    (muPInftyBaseChangeIso p f).hom.level v =
      (FiniteFlatCommGroupScheme.diagonalizableBaseChangeIso (ULift.{u} (ZMod (p ^ v))) f).hom :=
  isoMk_hom_level _ _ v

end TauCeti.AlgebraicGeometry.BarsottiTate
