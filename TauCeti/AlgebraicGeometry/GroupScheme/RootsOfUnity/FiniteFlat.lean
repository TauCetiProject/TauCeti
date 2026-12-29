/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.FiniteFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Exact
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Rank
import TauCeti.Data.ZMod.MulCastHom

/-!
# `μ_N` as a finite locally free group scheme, and its torsion subgroups

For a scheme `S` and `N ≥ 1`, the group scheme `μ_N = D_S(ℤ/Nℤ)` of `N`-th roots of unity is
finite locally free of rank `N` over `S` (`TauCeti.GroupScheme.finrank_mu`), whether or not `N` is
invertible on `S`. For `d` dividing `N`, the inclusion `μ_d ⟶ μ_N`
(`TauCeti.GroupScheme.muInclusion`, induced by the reduction `ℤ/Nℤ → ℤ/dℤ`) is the `d`-torsion of
`μ_N`: it is the fibre of the `d`-th power map of `μ_N` over the unit section
(`TauCeti.GroupScheme.isPullback_muInclusion`), because the kernel of the reduction is `d ℤ/Nℤ`.

These are the levels and transitions of the `p`-divisible group `μ_{p^∞} = (μ_{p^v})_v`.

## Main declarations

* `TauCeti.GroupScheme.finrank_mu`: `μ_N` has rank `N` over `S`.
* `TauCeti.GroupScheme.isPullback_muInclusion`: `μ_d` is the `d`-torsion of `μ_N`.
* `TauCeti.GroupScheme.mono_muInclusion`: the inclusion `μ_d ⟶ μ_N` is a monomorphism.
* `TauCeti.GroupScheme.exists_comp_muInclusion_iff`: a point of `μ_N` lies in `μ_d` exactly when it
  is killed by `d`.
* `TauCeti.GroupScheme.muIsoTorsion`: the isomorphism of `μ_d` with the kernel `μ_N[d]` of
  multiplication by `d` on `μ_N`, compatible with the inclusions into `μ_N`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.mu`: the case `μ_N = D_S(ℤ/Nℤ)`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.1 and 3.1.
* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable (S : Scheme.{u})

/-- **`μ_N` has rank `N`** over `S`, at every point. -/
theorem finrank_mu (N : ℕ) [NeZero N] (s : S) : (mu S N).X.hom.finrank s = N := by
  rw [finrank_diagonalizable, Nat.card_ulift, Nat.card_zmod]

/-- **`μ_d` is the `d`-torsion of `μ_N`.** For `d ∣ N`, the inclusion `μ_d ⟶ μ_N` is the fibre of
the `d`-th power map of `μ_N` over its unit section. -/
theorem isPullback_muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    IsPullback (muInclusion S h).hom.hom (toUnit (mu S d).X)
      (𝟙 (mu S N).X ^ d) η[(mu S N).X] := by
  rw [muInclusion_def]
  exact isPullback_diagonalizableMap_pow_of_exact S
    (fun y ↦ have ⟨x, hx⟩ := ZMod.castHom_surjective h y.down; ⟨ULift.up x, ULift.ext hx⟩)
    -- the kernel of the reduction is `d ℤ/Nℤ`, transported across `ULift`
    fun x ↦ ULift.ext_iff.trans ((ZMod.exact_nsmul_castHom h x.down).trans
      ⟨fun ⟨y, hy⟩ ↦ ⟨ULift.up y, ULift.ext hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.down, congrArg ULift.down hy⟩⟩)

/-- The inclusion `μ_d ⟶ μ_N` is a monomorphism of schemes over `S`. -/
instance mono_muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    Mono (muInclusion S h).hom.hom :=
  -- it is the base change of the unit section of `μ_N` along the `d`-th power map
  (isPullback_muInclusion S h).mono_fst_of_mono

variable {S} in
/-- A point of `μ_N` with values in `T` lies in `μ_d` exactly when it is killed by `d`. -/
theorem exists_comp_muInclusion_iff {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) {T : Over S}
    (x : T ⟶ (mu S N).X) : (∃ y, y ≫ (muInclusion S h).hom.hom = x) ↔ x ^ d = 1 := by
  refine ⟨?_, fun hx ↦ ⟨(isPullback_muInclusion S h).lift x (toUnit _) ?_,
    (isPullback_muInclusion S h).lift_fst _ _ _⟩⟩
  · rintro ⟨y, rfl⟩
    exact mu_comp_pow_eq_one y _
  · rw [MonObj.comp_pow, Category.comp_id, hx, Hom.one_def]

/-- For `d ∣ N`, the group scheme `μ_d` is isomorphic to the `d`-torsion subgroup scheme of the
commutative group scheme `μ_N`. -/
noncomputable def muIsoTorsion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    mu S d ≅ torsion (CommGrp.mk (mu S N).X) d :=
  have hd : torsionι (CommGrp.mk (mu S N).X) d ^ d = 1 := by
    simpa using torsionι_zpow (CommGrp.mk (mu S N).X) d
  have hi := (exists_comp_muInclusion_iff h (torsionι (CommGrp.mk (mu S N).X) d)).mpr hd
  let f : (mu S d).X ⟶ (torsion (CommGrp.mk (mu S N).X) d).X :=
    torsionLift (G := CommGrp.mk (mu S N).X) (muInclusion S h).hom.hom (by simp)
  have hf : f ≫ torsionι (CommGrp.mk (mu S N).X) d = (muInclusion S h).hom.hom :=
    torsionLift_ι _ _
  have : IsMonHom f := isMonHom_torsionLift _ _
  Grp.mkIso'
    { hom := f
      inv := hi.choose
      hom_inv_id := by
        rw [← cancel_mono (muInclusion S h).hom.hom, Category.assoc, hi.choose_spec, hf,
          Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (torsionι (CommGrp.mk (mu S N).X) d), Category.assoc, hf,
          hi.choose_spec, Category.id_comp] }

/-- The isomorphism of `μ_d` with the `d`-torsion of `μ_N` is compatible with the inclusions into
`μ_N`. -/
@[reassoc (attr := simp)]
theorem muIsoTorsion_hom_torsionι {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    (muIsoTorsion S h).hom.hom.hom ≫ torsionι (CommGrp.mk (mu S N).X) d =
      (muInclusion S h).hom.hom :=
  torsionLift_ι (G := CommGrp.mk (mu S N).X) _ _

/-- The inverse of the isomorphism of `μ_d` with the `d`-torsion of `μ_N` is compatible with the
inclusions into `μ_N`. -/
@[reassoc (attr := simp)]
theorem muIsoTorsion_inv_muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    (muIsoTorsion S h).inv.hom.hom ≫ (muInclusion S h).hom.hom =
      torsionι (CommGrp.mk (mu S N).X) d := by
  rw [← muIsoTorsion_hom_torsionι, ← Category.assoc]
  simp [← Grp.comp_hom_hom]

end TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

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
