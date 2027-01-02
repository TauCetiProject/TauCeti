/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.LeftPerfect
public import TauCeti.CategoryTheory.Projective.Cover
public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Weak
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Quotient

import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.ProjectiveCover
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Tor
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Projective
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Tensor
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.FlatDimension
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.ProjectiveCover
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TNilpotent
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.DimensionShift
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact

/-!
# Global dimension of left perfect categories

Let `C` be an essentially small preadditive category with radical `J = J(C)`, and write
`(C ⧸ J)(X, -)` for the right module `MorphismIdeal.quotientYoneda J.op (op X)`. This file proves
the homological statements of Bass and Eilenberg about left perfect categories:

* `TauCeti.ModCat.hasProjectiveDimensionLE_iff_isZero_tor`: over a left perfect category, a module
  `M` has projective dimension `≤ n` exactly when `Tor_{n+1}((C ⧸ J)(X, -), M)` vanishes for every
  object `X`;
* `TauCeti.ModCat.globalDimension_eq_weakGlobalDimension_of_isLeftPerfectCategory`: over a left
  perfect category, the global dimension of `Mod C` equals the weak global dimension of `C`;
* `TauCeti.ModCat.globalDimension_eq_iSup_flatDimension_quotientYoneda`: over a left perfect
  category, the global dimension of `Mod C` is the supremum of the flat dimensions of the right
  modules `(C ⧸ J)(X, -)`.

## Proof

The key step is `TauCeti.ModCat.isIso_of_isEssentialEpi_of_isZero_tor_one`. Let `p : P ⟶ M` be a
projective cover with kernel `K`. The kernel is superfluous in the projective module `P`, so it
lies in `J · P`. Tensoring `0 → K → P → M → 0` with `(C ⧸ J)(X, -)` computes `K(X) ⧸ (J · K)(X)
⟶ P(X) ⧸ (J · P)(X)` (`TauCeti.MorphismIdeal.quotientYonedaTensorIso`), which is zero, and the
long exact sequence of `Tor` shows that its kernel is a quotient of
`Tor₁((C ⧸ J)(X, -), M)`. If these groups vanish, then `J · K = K`, so `K = 0` when `J` is
T-nilpotent (Nakayama's lemma for all modules) and `p` is an isomorphism. Over a left perfect
category every module has a projective cover, so a module whose `Tor₁` against every
`(C ⧸ J)(X, -)` vanishes is projective
(`TauCeti.IsLeftPerfectCategory.projective_of_isZero_tor_one`).

Applied to the `n`-th syzygy of a projective resolution, dimension shifting gives the
Bass–Eilenberg criterion. Every flat module has a projective cover, which is then an isomorphism,
so flat modules are projective and the flat and projective dimensions of every module agree
(`TauCeti.IsLeftPerfectCategory.flatDimension_eq_projectiveDimension`). Taking suprema gives the
equality of the global and weak global dimensions, and the Bass–Eilenberg criterion, read through
the `Tor` characterization of the flat dimension of a right module, gives the supremum formula.

Eilenberg and Bass iterate projective covers into a minimal resolution `P_•`, whose differentials
land in `J · P_•`, and read off `Tor_n(C ⧸ J, M) ≅ P_n ⧸ J · P_n`. The argument here uses only one
projective cover, of the `n`-th syzygy, together with dimension shifting.

## References

* S. Eilenberg, *Homological dimension and syzygies*, Ann. of Math. 64 (1956), 328–336,
  Proposition 10 and Theorem 11, (iv) ⇒ (i), pp. 332–333.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, end of the proof of Theorem P, (2) ⇒ (3), p. 475.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

namespace ModCat

/-- **Projective covers with vanishing radical `Tor₁`.** Let the radical `J` of `C` be
T-nilpotent and let `p : P ⟶ M` be a projective cover. If `Tor₁((C ⧸ J)(X, -), M)` vanishes for
every object `X`, then `p` is an isomorphism. -/
theorem isIso_of_isEssentialEpi_of_isZero_tor_one
    (hJ : (jacobsonRadicalIdeal C : LeftMorphismIdeal C).IsTNilpotent) {P M : ModCat.{v} C}
    [Projective P] {p : P ⟶ M} (hp : IsEssentialEpi p)
    (h : ∀ X : C, IsZero (((tor 1).obj
      ((jacobsonRadicalIdeal C).op.quotientYoneda (op X))).obj M)) :
    IsIso p := by
  have := hp.epi
  let J : LeftMorphismIdeal C := jacobsonRadicalIdeal C
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel p)
  -- The kernel of a projective cover is superfluous, hence lies in `J · P`.
  have hker : Submodule.range (kernel.ι p) ≤ J.smul P := by
    refine le_jacobson_smul_of_isSuperfluous ?_
    rw [← OrderIso.isSuperfluous_iff (Submodule.orderIsoSubobject P),
      Submodule.orderIsoSubobject_range, imageSubobject_mono]
    exact (isEssentialEpi_iff_isSuperfluous_kernelSubobject p).1 hp
  -- The vanishing of `Tor₁` makes `K(X) ⧸ (J · K)(X) ⟶ P(X) ⧸ (J · P)(X)` injective, and this map
  -- is zero, so `J · K = K`.
  have htop : J.smul (kernel p) = ⊤ := by
    refine eq_top_iff.2 (Submodule.le_def.2 fun ⟨X⟩ x _ ↦ ?_)
    let e := (jacobsonRadicalIdeal C).quotientYonedaTensorIso X
    have : Mono ((tensor.obj ((jacobsonRadicalIdeal C).op.quotientYoneda (op X))).map
        (kernel.ι p)) :=
      (hS.torConnectingToTensorObj_exact _).mono_g ((h X).eq_of_src _ _)
    have hmono : Mono ((yonedaTensorQuotient ((jacobsonRadicalIdeal C).op.yonedaSubmodule
        (op X))).map (kernel.ι p)) := by
      rw [← NatIso.naturality_1 e]
      infer_instance
    have hx : (kernel.ι p).hom.app (op X) x ∈
        yonedaTensorSubgroup ((jacobsonRadicalIdeal C).op.yonedaSubmodule (op X)) P := by
      rw [MorphismIdeal.yonedaTensorSubgroup_eq_carrier_smul]
      exact Submodule.le_def.1 hker (op X) ((Submodule.mem_range _).2 ⟨x, rfl⟩)
    -- The image of the class of `x` is the class of `ι x`, which vanishes as `ι x ∈ J · P`.
    have h0 := (AddCommGrpCat.mono_iff_injective _).1 hmono
      (a₁ := QuotientAddGroup.mk' _ x) (a₂ := 0) (by
        rwa [yonedaTensorQuotient_map_mk', map_zero, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff])
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      MorphismIdeal.yonedaTensorSubgroup_eq_carrier_smul] at h0
    exact h0
  have : Mono p := Preadditive.mono_of_isZero_kernel p (hJ.isZero_of_smul_eq_top htop)
  exact isIso_of_mono_of_epi p

end ModCat

namespace IsLeftPerfectCategory

open ModCat

variable [IsLeftPerfectCategory C]

/-- Over a left perfect category, a module `M` is projective when `Tor₁((C ⧸ J)(X, -), M)`
vanishes for every object `X`, where `J` is the radical of `C`. -/
theorem projective_of_isZero_tor_one {M : ModCat.{v} C}
    (h : ∀ X : C, IsZero (((tor 1).obj
      ((jacobsonRadicalIdeal C).op.quotientYoneda (op X))).obj M)) :
    Projective M := by
  obtain ⟨P, p, _, hp⟩ := (hasProjectiveCover_iff M).1 (hasProjectiveCover M)
  have := isIso_of_isEssentialEpi_of_isZero_tor_one (P := P) isTNilpotent hp h
  exact Projective.of_iso (asIso p) inferInstance

/-- Over a left perfect category, every flat module is projective. -/
theorem projective_of_flat (M : ModCat.{v} C) [M.Flat] : Projective M := by
  obtain ⟨P, p, _, hp⟩ := (hasProjectiveCover_iff M).1 (hasProjectiveCover M)
  exact Flat.projective_of_isEssentialEpi hp

/-- Over a left perfect category, every module has equal flat and projective dimensions. -/
theorem flatDimension_eq_projectiveDimension (M : ModCat.{v} C) :
    M.flatDimension = projectiveDimension M :=
  flatDimension_eq_projectiveDimension_of_flat_projective (fun N _ ↦ projective_of_flat N) M

end IsLeftPerfectCategory

namespace ModCat

variable [IsLeftPerfectCategory C]

/-- **The Bass–Eilenberg criterion.** Over a left perfect category with radical `J`, a module
`M` has projective dimension `≤ n` exactly when `Tor_{n+1}((C ⧸ J)(X, -), M)` vanishes for every
object `X`. -/
theorem hasProjectiveDimensionLE_iff_isZero_tor (M : ModCat.{v} C) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ ∀ X : C, IsZero (((tor (n + 1)).obj
      ((jacobsonRadicalIdeal C).op.quotientYoneda (op X))).obj M) := by
  refine ⟨fun _ X ↦ ?_, fun h ↦ ?_⟩
  · have := hasFlatDimensionLT_of_hasProjectiveDimensionLT M (n + 1)
    exact HasFlatDimensionLT.isZero_tor le_rfl _
  · -- The `n`-th syzygy passes the `Tor₁` test, so it is projective, hence flat.
    let P := CategoryTheory.projectiveResolution M
    have := IsLeftPerfectCategory.projective_of_isZero_tor_one fun X ↦
      (P.isZero_tor_succ_iff_isZero_tor_one_opcycles _ n).1 (h X)
    have : M.HasFlatDimensionLE n := (hasFlatDimensionLE_iff_forall_isZero_tor M n).2 fun G ↦
      (P.isZero_tor_succ_iff_isZero_tor_one_opcycles G n).2 (Flat.isZero_tor_one G)
    exact hasProjectiveDimensionLT_of_flat_projective
      (fun N _ ↦ IsLeftPerfectCategory.projective_of_flat N) M (n + 1)

variable (C) in
/-- **Global and weak global dimension of a left perfect category.** Over a left perfect category,
the global dimension of the category of left modules equals the weak global dimension. -/
theorem globalDimension_eq_weakGlobalDimension_of_isLeftPerfectCategory :
    Abelian.globalDimension (ModCat.{v} C) = weakGlobalDimension C := by
  simp only [Abelian.globalDimension_def, weakGlobalDimension_def,
    IsLeftPerfectCategory.flatDimension_eq_projectiveDimension]

variable (C) in
/-- Over a left perfect category with radical `J`, the global dimension of the category of left
modules is the supremum of the flat dimensions of the right modules `(C ⧸ J)(X, -)`. -/
theorem globalDimension_eq_iSup_flatDimension_quotientYoneda :
    Abelian.globalDimension (ModCat.{v} C) =
      ⨆ X : C, ((jacobsonRadicalIdeal C).op.quotientYoneda (op X)).flatDimension := by
  suffices h : ∀ d : WithBot ℕ∞, Abelian.globalDimension (ModCat.{v} C) ≤ d ↔
      ⨆ X : C, ((jacobsonRadicalIdeal C).op.quotientYoneda (op X)).flatDimension ≤ d from
    ((h _).2 le_rfl).antisymm ((h _).1 le_rfl)
  intro d
  induction d using WithBot.recBotCoe with
  | bot =>
    -- Both sides are `⊥` exactly when every object of `C` is zero.
    rw [le_bot_iff, le_bot_iff, globalDimension_eq_weakGlobalDimension_of_isLeftPerfectCategory,
      weakGlobalDimension_eq_bot_iff, iSup_eq_bot]
    refine forall_congr' fun X ↦ ?_
    rw [flatDimension_eq_bot_iff, MorphismIdeal.isZero_quotientYoneda_iff,
      MorphismIdeal.mem_op_hom, unop_id, jacobsonRadicalIdeal_hom]
    refine ⟨fun h ↦ ?_, fun h ↦ (IsZero.iff_id_eq_zero X).2
      (id_eq_zero_of_isIso_of_mem_jacobsonRadical h)⟩
    rw [h.eq_of_src (𝟙 X) 0]
    exact zero_mem _
  | coe d =>
    induction d with
    | top => simp
    | coe n =>
      simp only [ENat.WithBot.coe_eq_natCast,
        Abelian.globalDimension_le_iff_hasProjectiveDimensionLE,
        hasProjectiveDimensionLE_iff_isZero_tor, iSup_le_iff, flatDimension_le_iff,
        hasFlatDimensionLE_iff_forall_isZero_tor_obj]
      exact forall_comm

end ModCat

end TauCeti
