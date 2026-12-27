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
* `TauCeti.GroupScheme.muInclusion`: the inclusion `μ_d ⟶ μ_N` for `d ∣ N`, with
  `muInclusion_self` and `muInclusion_comp_muInclusion`.
* `TauCeti.GroupScheme.isPullback_muInclusion`: `μ_d` is the `d`-torsion of `μ_N`.
* `TauCeti.GroupScheme.mapGrp_map_muInclusion_comp_diagonalizableBaseChangeIso_hom`: the
  inclusions commute with base change.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.diagonalizable`: `D_S(A)` for a finite
  abelian group `A`, as a finite locally free commutative group scheme, with its rank
  `finrank_structureMap_diagonalizable` and its base change `diagonalizableBaseChangeIso`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.mu`: the case `μ_N = D_S(ℤ/Nℤ)`.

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

/-- **The inclusion `μ_d ⟶ μ_N`** for `d ∣ N`: the homomorphism induced by the reduction
`ℤ/Nℤ → ℤ/dℤ` on character groups (`muInclusion_def`). -/
noncomputable def muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) : mu S d ⟶ mu S N :=
  diagonalizableMap S (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

/-- The inclusion `μ_d ⟶ μ_N` is `diagonalizableMap` of the reduction `ℤ/Nℤ → ℤ/dℤ`. -/
theorem muInclusion_def {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    muInclusion S h = diagonalizableMap S (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)) :=
  (rfl)

/-- The inclusion `μ_N ⟶ μ_N` is the identity. -/
@[simp]
theorem muInclusion_self (N : ℕ) [NeZero N] : muInclusion S (dvd_refl N) = 𝟙 _ := by
  rw [muInclusion_def, ZMod.castHom_self, ← diagonalizableMap_id]
  rfl

/-- The inclusions compose: `μ_d ⟶ μ_e ⟶ μ_N` is the inclusion `μ_d ⟶ μ_N`. -/
@[reassoc (attr := simp)]
theorem muInclusion_comp_muInclusion {d e N : ℕ} [NeZero d] [NeZero e] [NeZero N] (h : d ∣ e)
    (h' : e ∣ N) : muInclusion S h ≫ muInclusion S h' = muInclusion S (h.trans h') := by
  rw [muInclusion_def, muInclusion_def, muInclusion_def, ← diagonalizableMap_comp,
    ← ZMod.castHom_comp h h']
  rfl

/-- **`μ_d` is the `d`-torsion of `μ_N`.** For `d ∣ N`, the inclusion `μ_d ⟶ μ_N` is the fibre of
the `d`-th power map of `μ_N` over its unit section. -/
theorem isPullback_muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    IsPullback (muInclusion S h).hom.hom (CartesianMonoidalCategory.toUnit (mu S d).X)
      (𝟙 (mu S N).X ^ d) η[(mu S N).X] :=
  isPullback_diagonalizableMap_pow_of_exact S
    (fun y ↦ have ⟨x, hx⟩ := ZMod.castHom_surjective h y.down; ⟨ULift.up x, ULift.ext hx⟩)
    -- the kernel of the reduction is `d ℤ/Nℤ`, transported across `ULift`
    fun x ↦ ULift.ext_iff.trans ((ZMod.exact_nsmul_castHom h x.down).trans
      ⟨fun ⟨y, hy⟩ ↦ ⟨ULift.up y, ULift.ext hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.down, congrArg ULift.down hy⟩⟩)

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

section Diagonalizable

variable (S : Scheme.{u}) (A : Type u) [AddCommGroup A] [Finite A]

/-- **The diagonalizable group scheme `D_S(A)`** of a finite abelian group `A`, as a finite locally
free commutative group scheme over `S`. The definition is exposed so that its group object is
`GroupScheme.diagonalizable S A` without transport (`grpMk_diagonalizable`). -/
@[expose]
noncomputable def diagonalizable : FiniteFlatCommGroupScheme S :=
  ofGrp (GroupScheme.diagonalizable S A)

/-- The scheme underlying `FiniteFlatCommGroupScheme.diagonalizable S A` is that of `D_S(A)`. -/
@[simp]
theorem diagonalizable_carrier :
    (diagonalizable S A).carrier = (GroupScheme.diagonalizable S A).X.left :=
  (rfl)

/-- The structure morphism of `FiniteFlatCommGroupScheme.diagonalizable S A` is that of
`D_S(A)`. -/
@[simp]
theorem diagonalizable_structureMap :
    (diagonalizable S A).structureMap = (GroupScheme.diagonalizable S A).X.hom :=
  (rfl)

/-- The object of `Over S` underlying `FiniteFlatCommGroupScheme.diagonalizable S A` is that of
`D_S(A)`. -/
@[simp↓]
theorem diagonalizable_toOver :
    (diagonalizable S A).toOver = (GroupScheme.diagonalizable S A).X :=
  (rfl)

/-- The group object underlying `FiniteFlatCommGroupScheme.diagonalizable S A` is `D_S(A)`. -/
@[simp]
theorem grpMk_diagonalizable :
    Grp.mk (diagonalizable S A).toOver = GroupScheme.diagonalizable S A :=
  (rfl)

/-- `FiniteFlatCommGroupScheme.diagonalizable S A` has rank `|A|` over `S`. -/
theorem finrank_structureMap_diagonalizable (s : S) :
    (diagonalizable S A).structureMap.finrank s = Nat.card A :=
  GroupScheme.finrank_diagonalizable S A s

variable {S} in
/-- The base change of `D_S(A)` along `f : S' ⟶ S` is `D_{S'}(A)`, as finite locally free
commutative group schemes. -/
noncomputable def diagonalizableBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (diagonalizable S A).baseChange f ≅ diagonalizable S' A :=
  isoMk (eqToIso ((diagonalizable S A).grpMk_baseChange f) ≪≫
    GroupScheme.diagonalizableBaseChangeIso A f)

variable {S} in
/-- The group-object morphism underlying `diagonalizableBaseChangeIso` is
`GroupScheme.diagonalizableBaseChangeIso`. -/
@[simp]
theorem diagonalizableBaseChangeIso_hom_hom {S' : Scheme.{u}} (f : S' ⟶ S) :
    (diagonalizableBaseChangeIso A f).hom.hom =
      eqToHom ((diagonalizable S A).grpMk_baseChange f) ≫
        (GroupScheme.diagonalizableBaseChangeIso A f).hom := by
  rw [diagonalizableBaseChangeIso, isoMk_hom, homMk_hom]
  exact Iso.trans_hom _ _

end Diagonalizable

variable (S : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The group scheme `μ_N` of `N`-th roots of unity**, as a finite locally free commutative group
scheme over `S`: the case `A = ℤ/Nℤ` of `FiniteFlatCommGroupScheme.diagonalizable`, whose group
object is `GroupScheme.mu S N`. Its base change is `diagonalizableBaseChangeIso`. -/
noncomputable abbrev mu : FiniteFlatCommGroupScheme S :=
  diagonalizable S (ULift.{u} (ZMod N))

/-- `FiniteFlatCommGroupScheme.mu S N` has rank `N` over `S`. -/
theorem finrank_structureMap_mu (s : S) : (mu S N).structureMap.finrank s = N :=
  GroupScheme.finrank_mu S N s

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
