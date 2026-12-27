/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Exact
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Rank
import TauCeti.Data.ZMod.MulCastHom

/-!
# `μ_N` as a finite locally free group scheme, and its torsion subgroups

For a scheme `S` and `N ≥ 1`, the group scheme `μ_N = D_S(ℤ/Nℤ)` of `N`-th roots of unity is
finite locally free of rank `N` over `S` (`TauCeti.GroupScheme.finrank_mu`), whether or not `N` is
invertible on `S`. For `d` dividing `N`, the reduction `ℤ/Nℤ → ℤ/dℤ` induces the inclusion
`μ_d ⟶ μ_N` (`TauCeti.GroupScheme.muInclusion`), and this inclusion is the `d`-torsion of `μ_N`:
it is the fibre of the `d`-th power map of `μ_N` over the unit section
(`TauCeti.GroupScheme.isPullback_muInclusion`), because the kernel of the reduction is `d ℤ/Nℤ`.

These are the levels and transitions of the `p`-divisible group `μ_{p^∞} = (μ_{p^v})_v`.

## Main declarations

* `TauCeti.GroupScheme.finrank_mu`: `μ_N` has rank `N` over `S`.
* `TauCeti.GroupScheme.muInclusion`: the inclusion `μ_d ⟶ μ_N` for `d ∣ N`.
* `TauCeti.GroupScheme.isPullback_muInclusion`: `μ_d` is the `d`-torsion of `μ_N`.
* `TauCeti.GroupScheme.mapGrp_map_muInclusion_comp_diagonalizableBaseChangeIso_hom`: the
  inclusions commute with base change.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.mu`: `μ_N` as a finite locally free
  commutative group scheme, with its base change `muBaseChangeIso`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.1 and 3.1.
* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable (S : Scheme.{u})

/-- **`μ_N` has rank `N`** over `S`, at every point. -/
theorem finrank_mu (N : ℕ) [NeZero N] (s : S) : (mu S N).X.hom.finrank s = N := by
  rw [finrank_diagonalizable, Nat.card_ulift, Nat.card_zmod]

/-- The reduction `ℤ/Nℤ → ℤ/dℤ` of lifted cyclic groups, for `d ∣ N`: the character map of the
inclusion `μ_d ⟶ μ_N`. -/
private def uliftCastHom {d N : ℕ} (h : d ∣ N) : ULift.{u} (ZMod N) →+ ULift.{u} (ZMod d) :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)

private theorem uliftCastHom_surjective {d N : ℕ} (h : d ∣ N) :
    Function.Surjective (uliftCastHom.{u} h) := fun y ↦
  have ⟨x, hx⟩ := ZMod.castHom_surjective h y.down
  ⟨ULift.up x, ULift.ext hx⟩

/-- The kernel of the reduction `ℤ/Nℤ → ℤ/dℤ` is `d ℤ/Nℤ`. -/
private theorem exact_nsmul_uliftCastHom {d N : ℕ} (h : d ∣ N) :
    Function.Exact (d • AddMonoidHom.id (ULift.{u} (ZMod N))) (uliftCastHom.{u} h) := by
  obtain ⟨m, rfl⟩ := h
  intro x
  rw [Set.mem_range]
  refine (ULift.ext_iff.trans (ZMod.castHom_eq_zero_iff_natCast_dvd d (mul_comm m d) x.down)).trans
    ⟨fun ⟨y, hy⟩ ↦ ⟨ULift.up y, ULift.ext ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y.down, ?_⟩⟩
  · simp [hy, nsmul_eq_mul]
  · rw [← hy]
    simp [nsmul_eq_mul]

/-- **The inclusion `μ_d ⟶ μ_N`** for `d ∣ N`: the homomorphism induced by the reduction
`ℤ/Nℤ → ℤ/dℤ` on character groups. -/
noncomputable def muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) : mu S d ⟶ mu S N :=
  diagonalizableMap S (uliftCastHom h)

/-- **`μ_d` is the `d`-torsion of `μ_N`.** For `d ∣ N`, the inclusion `μ_d ⟶ μ_N` is the fibre of
the `d`-th power map of `μ_N` over its unit section. -/
theorem isPullback_muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    IsPullback (muInclusion S h).hom.hom (CartesianMonoidalCategory.toUnit (mu S d).X)
      (𝟙 (mu S N).X ^ d) η[(mu S N).X] :=
  isPullback_diagonalizableMap_pow_of_exact S (uliftCastHom_surjective h)
    (exact_nsmul_uliftCastHom h)

/-- The inclusions `μ_d ⟶ μ_N` commute with base change along `f : S' ⟶ S`. -/
@[reassoc]
theorem mapGrp_map_muInclusion_comp_diagonalizableBaseChangeIso_hom {S' : Scheme.{u}}
    (f : S' ⟶ S) {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    (Over.pullback f).mapGrp.map (muInclusion S h) ≫
        (diagonalizableBaseChangeIso (ULift.{u} (ZMod N)) f).hom =
      (diagonalizableBaseChangeIso (ULift.{u} (ZMod d)) f).hom ≫ muInclusion S' h :=
  diagonalizableBaseChangeIso_hom_naturality f _

end TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable (S : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The group scheme `μ_N` of `N`-th roots of unity**, as a finite locally free commutative group
scheme over `S`. The definition is exposed so that its group object is `GroupScheme.mu S N`
without transport (`grpMk_mu`). -/
@[expose]
noncomputable def mu : FiniteFlatCommGroupScheme S :=
  ofGrp (GroupScheme.mu S N)

/-- The object of `Over S` underlying `FiniteFlatCommGroupScheme.mu S N` is that of `μ_N`. -/
@[simp↓]
theorem mu_toOver : (mu S N).toOver = (GroupScheme.mu S N).X :=
  (rfl)

/-- The group object underlying `FiniteFlatCommGroupScheme.mu S N` is `μ_N`. -/
@[simp]
theorem grpMk_mu : Grp.mk (mu S N).toOver = GroupScheme.mu S N :=
  (rfl)

/-- `FiniteFlatCommGroupScheme.mu S N` has rank `N` over `S`. -/
@[simp]
theorem finrank_structureMap_mu (s : S) : (mu S N).structureMap.finrank s = N :=
  GroupScheme.finrank_mu S N s

variable {S} in
/-- The base change of `μ_N` along `f : S' ⟶ S` is `μ_N` over `S'`, as finite locally free
commutative group schemes. -/
noncomputable def muBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (mu S N).baseChange f ≅ mu S' N :=
  isoMk (eqToIso ((mu S N).grpMk_baseChange f) ≪≫
    GroupScheme.diagonalizableBaseChangeIso (ULift.{u} (ZMod N)) f)

variable {S} in
/-- The group-object morphism underlying `muBaseChangeIso` is
`GroupScheme.diagonalizableBaseChangeIso`. -/
@[simp]
theorem muBaseChangeIso_hom_hom {S' : Scheme.{u}} (f : S' ⟶ S) :
    (muBaseChangeIso N f).hom.hom =
      eqToHom ((mu S N).grpMk_baseChange f) ≫
        (GroupScheme.diagonalizableBaseChangeIso (ULift.{u} (ZMod N)) f).hom := by
  rw [muBaseChangeIso, isoMk_hom, homMk_hom]
  exact Iso.trans_hom _ _

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
