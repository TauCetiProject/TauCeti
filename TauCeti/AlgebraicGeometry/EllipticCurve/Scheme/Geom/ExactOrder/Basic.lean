/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PointsDivisor
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.ClosedSubgroup.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.CommGrp
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.CategoryTheory.Comma.Over.StrictInitial
import TauCeti.CategoryTheory.Monoidal.Grp.Subobject
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.OrderOfElement.ZMod

/-!
# Points of exact order `N` on an elliptic curve

Let `E` be an elliptic curve over a scheme `S` and `P` an `S`-point of `E`. Following Katz and
Mazur, `P` has **exact order `N`** when the relative effective Cartier divisor

  `D = [P] + [2P] + ⋯ + [NP]`

on `E` is a subgroup scheme of `E`. This is Drinfeld's notion of a point of exact order `N`, and it
is the definition of a `[Γ₁(N)]`-structure over an arbitrary base. It is not a condition on the
order of `P` in a group of points: over a base of characteristic `p`, the divisor `p[0]` is the
kernel of the relative Frobenius of `E`, so the zero section has exact order `p`.

Each `[aP]` is the divisor of the section `aP` of the smooth separated curve `E ⟶ S`, cut out by
its ideal sheaf, and the sum of divisors is the product of ideal sheaves
(`EllipticCurveGeom.multiplesDivisor`), the divisor of the family of points `P, 2P, …, NP`
(`EllipticCurveGeom.multiplesDivisor_eq_pointsDivisor`). The subgroup condition asks that the
closed subscheme `D` carry a group-scheme structure for which its inclusion into `E` is a
homomorphism (`EllipticCurveGeom.IsOfExactOrder`); by the closed-subgroup criterion this says that
the ideal sheaf of `D` vanishes on the identity, on the sum of two points of `D` and on the
negative of a point of `D`, scheme-theoretically.

The main theorem is that a point of exact order `N` is killed by `N`
(`EllipticCurveGeom.IsOfExactOrder.pow_eq_one`), so it is an `S`-point of the `N`-torsion `E[N]`
(`EllipticCurveGeom.IsOfExactOrder.comp_mulBy_eq_one`). This holds over every base, including
nonreduced ones, with no finiteness or rank hypothesis on `D`.

Multiplying an `N`-torsion point by a unit modulo `N` permutes its multiples with their
multiplicities. In particular it preserves exact order, even when `N` is not invertible on `S`.

Points of exact order `N` are stable under base change
(`EllipticCurveGeom.IsOfExactOrder.pointsPullback`): along a pullback square of elliptic curves,
the divisor `[P'] + ⋯ + [NP']` of the base change `P'` of `P` is the inverse image of
`[P] + ⋯ + [NP]`, and the inverse image of a closed subgroup scheme is again a closed subgroup
scheme (`EllipticCurveGeom.exists_grpObj_isMonHom_comap`). This is the base-change functoriality
of `[Γ₁(N)]`-structures.

Following `EllipticCurveGeom.mulBy`, the group law on points of `E` is written multiplicatively:
`P ^ a` is the point `aP`, and `1` is the zero section.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor E P N`: the divisor
  `[P] + [2P] + ⋯ + [NP]`, as an ideal sheaf on `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisorSection E P N`: the canonical
  sections of `[P] + [2P] + ⋯ + [NP]` over `S` lifting `P, 2P, …, NP`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder E P N`: the point `P` has exact
  order `N` in the sense of Katz and Mazur.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_iff_of_multiplesDivisor_eq`:
  exact order can be checked on any ideal sheaf equal to the multiples divisor.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.of_multiplesDivisor_eq`: points with
  the same multiples divisor have the same Drinfeld exact order at that level.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_iff`: the closed-subgroup criterion
  for `IsOfExactOrder`, in terms of the ideal sheaf of `[P] + ⋯ + [NP]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_eq_pointsDivisor`:
  `[P] + ⋯ + [NP]` is the divisor of the family of points `P, 2P, …, NP`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isRelativeEffectiveCartier_multiplesDivisor`:
  `[P] + ⋯ + [NP]` is a relative effective Cartier divisor on `E` over `S`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.coe_support_multiplesDivisor`: the support of
  `[P] + ⋯ + [NP]` is the union of the images of `P, …, NP`. Over a field, a rational point on it
  is one of `P, …, NP`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_eq_pow_of_mem_support_multiplesDivisor`).
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_comap_leftTranslation_hom`: translation by
  `Q` pulls the divisor `[x]` of a point back to `[x - Q]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.pow_eq_one`: a point of exact order
  `N` is killed by `N`; `IsOfExactOrder.comp_mulBy_eq_one` is the same statement for
  multiplication by `N`, which places the point in `E[N]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_eq_pointsDivisor_of_isUnit`: for
  `N ≠ 0`, the image of a generator of `ℤ/Nℤ` gives the divisor of the full family of images.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_zpow`: a unit modulo `N` preserves
  the multiples divisor of an `N`-torsion point.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.zpow`: a unit modulo `N` preserves
  exact order `N`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_one_iff`: the only point of exact
  order one is the zero section.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isEmpty_of_isOfExactOrder_zero`: a point of exact
  order zero exists only over the empty scheme.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_eq_iff`: over a field, the points
  with the same multiples divisor as an `N`-torsion point `P` are the `aP` for units `a` of `ℤ/Nℤ`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_pointsPullback`: the divisor
  `[P] + ⋯ + [NP]` commutes with base change.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.pointsPullback`: points of exact
  order `N` are stable under base change.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_pointsPullback_baseChange_iff`: the
  base change of `P` along `f` has exact order `N` exactly when the base change along `f` of the
  divisor `[P] + ⋯ + [NP]` is a subgroup scheme of the base change of `E`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 (points of exact order
  `N`) and §3.2 (`[Γ₁(N)]`-structures).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)

/-- The divisor `[P] + [2P] + ⋯ + [NP]` of the first `N` positive multiples of an `S`-point `P` of
an elliptic curve `E` over `S`, as an ideal sheaf on `E`: the product of the ideal sheaves of the
sections `P ^ a` for `1 ≤ a ≤ N`. For `N = 0` it is the empty divisor `⊤`. -/
noncomputable def multiplesDivisor (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) :
    E.carrier.IdealSheafData :=
  ∏ a ∈ Finset.range N, (P ^ (a + 1)).left.ker

/-- **Points of exact order `N`** (Katz–Mazur). An `S`-point `P` of an elliptic curve `E` over `S`
has exact order `N` when the closed subscheme of the divisor `[P] + [2P] + ⋯ + [NP]` is a subgroup
scheme of `E`: it carries a group-object structure in `Over S` for which its inclusion into `E` is
a homomorphism. By the closed-subgroup criterion
(`TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_le`), such a structure is unique when it
exists. The divisor is indexed by `1 ≤ a ≤ N`, not by residues modulo `N`, since `NP = 0` is a
consequence (`IsOfExactOrder.pow_eq_one`) rather than an assumption. No rank condition is imposed:
being a sum of `N` divisors of degree one, the divisor already has degree `N`. -/
def IsOfExactOrder (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) : Prop :=
  ∃ _ : GrpObj (Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap)),
    IsMonHom (Over.homMk (E.multiplesDivisor P N).subschemeι :
      Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)

variable {E}

/-- A point `P` has exact order `N` exactly when the closed subscheme of `[P] + ⋯ + [NP]` is a
subgroup scheme of `E`. -/
theorem isOfExactOrder_def {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ} :
    E.IsOfExactOrder P N ↔
      ∃ _ : GrpObj (Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap)),
        IsMonHom (Over.homMk (E.multiplesDivisor P N).subschemeι :
          Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
            Over.mk E.structureMap) :=
  Iff.rfl

/-- If the multiples divisor of `P` at level `N` equals `D`, then `P` has exact order `N` exactly
when the closed subscheme cut out by `D` is a subgroup scheme of `E`. -/
theorem isOfExactOrder_iff_of_multiplesDivisor_eq {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    {N : ℕ} {D : E.carrier.IdealSheafData} (hD : E.multiplesDivisor P N = D) :
    E.IsOfExactOrder P N ↔
      ∃ _ : GrpObj (Over.mk (D.subschemeι ≫ E.structureMap)),
        IsMonHom (Over.homMk D.subschemeι :
          Over.mk (D.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap) := by
  subst hD
  exact isOfExactOrder_def

/-- If `P` has Drinfeld exact order `N` and `Q` has the same multiples divisor at level `N`,
then `Q` also has exact order `N`. -/
theorem IsOfExactOrder.of_multiplesDivisor_eq {P Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    {N : ℕ} (h : E.IsOfExactOrder P N)
    (hD : E.multiplesDivisor Q N = E.multiplesDivisor P N) : E.IsOfExactOrder Q N :=
  (isOfExactOrder_iff_of_multiplesDivisor_eq hD).mpr (isOfExactOrder_def.mp h)

/-- Over an empty base every object of `Over S` is a group object and every morphism to a group
object is a monoid homomorphism, so every point has exact order `N`. -/
theorem isOfExactOrder_of_isEmpty [IsEmpty S]
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ} : E.IsOfExactOrder P N := by
  have ht (X : Over S) : IsTerminal X := Over.isTerminalOfIsInitial isInitialOfIsEmpty X
  rw [isOfExactOrder_def]
  let X := Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap)
  let _ : MonObj X :=
    { one := (ht _).from _, mul := (ht _).from _, one_mul := (ht _).hom_ext _ _,
      mul_one := (ht _).hom_ext _ _, mul_assoc := (ht _).hom_ext _ _ }
  let _ : GrpObj X :=
    { inv := (ht _).from _, left_inv := (ht _).hom_ext _ _, right_inv := (ht _).hom_ext _ _ }
  exact ⟨inferInstance, { one_hom := (ht _).hom_ext _ _, mul_hom := (ht _).hom_ext _ _ }⟩

/-- **The closed-subgroup criterion for points of exact order `N`.** A point `P` has exact order
`N` exactly when the ideal sheaf of `D = [P] + ⋯ + [NP]` vanishes on the identity, on the product
of two points of `D` and on the inverse of a point of `D`. -/
theorem isOfExactOrder_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ} :
    E.IsOfExactOrder P N ↔
      E.multiplesDivisor P N ≤ E.zero.ker ∧
      E.multiplesDivisor P N ≤ (((Over.homMk (E.multiplesDivisor P N).subschemeι :
          Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
            Over.mk E.structureMap) ⊗ₘ (Over.homMk (E.multiplesDivisor P N).subschemeι :
          Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
            Over.mk E.structureMap)) ≫ μ[Over.mk E.structureMap]).left.ker ∧
      E.multiplesDivisor P N ≤ ((Over.homMk (E.multiplesDivisor P N).subschemeι :
          Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
            Over.mk E.structureMap) ≫ ι[Over.mk E.structureMap]).left.ker := by
  let i : Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
      Over.mk E.structureMap := Over.homMk (E.multiplesDivisor P N).subschemeι
  have : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (E.multiplesDivisor P N).subschemeι)
  have hi : i.left.ker = E.multiplesDivisor P N := Scheme.IdealSheafData.ker_subschemeι _
  rw [IsOfExactOrder, GroupScheme.exists_grpObj_isMonHom_iff_ker_le i, hi, one_left]

/-- The divisor of the first zero multiples of a point is empty. -/
@[simp]
theorem multiplesDivisor_zero (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    E.multiplesDivisor P 0 = ⊤ := by
  simp [multiplesDivisor]

/-- The divisor of the first `N` multiples of the zero section is the zero section counted `N`
times. -/
@[simp]
theorem multiplesDivisor_one_left (N : ℕ) : E.multiplesDivisor 1 N = E.zero.ker ^ N := by
  simp [multiplesDivisor, hom_one_left]

/-- **No point has exact order zero over a nonempty base**: the divisor of the first zero multiples
is empty, and the unit of a group structure on it would be a section of it over `S`. -/
theorem isEmpty_of_isOfExactOrder_zero {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (h : E.IsOfExactOrder P 0) : IsEmpty S := by
  obtain ⟨_, -⟩ := isOfExactOrder_def.mp h
  have : IsEmpty (E.multiplesDivisor P 0).subscheme := by
    rw [multiplesDivisor_zero]
    infer_instance
  -- the unit of the group structure on the divisor is a section of it over the base of the unit
  -- object of `Over S`, which is `S`
  have h := Function.isEmpty (β := (E.multiplesDivisor P 0).subscheme)
    (η[Over.mk ((E.multiplesDivisor P 0).subschemeι ≫ E.structureMap)]).left
  rwa [Over.tensorUnit_left] at h

/-- `[P] + ⋯ + [(N + 1)P]` is `[P] + ⋯ + [NP]` plus `[(N + 1)P]`. -/
theorem multiplesDivisor_succ (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) :
    E.multiplesDivisor P (N + 1) =
      E.multiplesDivisor P N * Scheme.Hom.ker (Y := E.carrier) (P ^ (N + 1)).left :=
  Finset.prod_range_succ _ _

/-- `[P] + [2P] + ⋯ + [NP]` is the divisor of the family of points `P, 2P, …, NP`, indexed by
`Fin N`. -/
theorem multiplesDivisor_eq_pointsDivisor (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) :
    E.multiplesDivisor P N = E.pointsDivisor fun a : Fin N ↦ P ^ (a.val + 1) := by
  rw [multiplesDivisor, pointsDivisor_def,
    Fin.prod_univ_eq_prod_range (fun a ↦ (P ^ (a + 1)).left.ker)]

/-- The divisor `[P] + [2P] + ⋯ + [NP]` is a relative effective Cartier divisor on `E` over `S`. -/
theorem isRelativeEffectiveCartier_multiplesDivisor (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    (N : ℕ) : (E.multiplesDivisor P N).IsRelativeEffectiveCartier E.structureMap := by
  rw [multiplesDivisor_eq_pointsDivisor]
  exact isRelativeEffectiveCartier_pointsDivisor _

/-- Each of the points `P, 2P, …, NP` lies on the divisor `[P] + [2P] + ⋯ + [NP]`. -/
theorem multiplesDivisor_le_ker {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N a : ℕ}
    (ha : a < N) : E.multiplesDivisor P N ≤ (P ^ (a + 1)).left.ker := by
  rw [multiplesDivisor_eq_pointsDivisor]
  exact pointsDivisor_le_ker (fun i : Fin N ↦ P ^ (i.val + 1)) ⟨a, ha⟩

/-- The canonical lift of `P ^ (a + 1)` (`a : Fin N`) to a section of the closed subscheme cut out
by `E.multiplesDivisor P N = [P] + [2P] + ⋯ + [NP]`. -/
noncomputable def multiplesDivisorSection (E : EllipticCurveGeom S)
    (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) (a : Fin N) :
    S ⟶ (E.multiplesDivisor P N).subscheme :=
  IsClosedImmersion.lift (E.multiplesDivisor P N).subschemeι (P ^ (a.val + 1)).left
    ((Scheme.IdealSheafData.ker_subschemeι _).symm ▸ E.multiplesDivisor_le_ker a.isLt)

/-- Composing `multiplesDivisorSection E P N a` with the closed immersion of
`[P] + [2P] + ⋯ + [NP]` into `E` recovers `(P ^ (a.val + 1)).left`. -/
@[reassoc (attr := simp)]
theorem multiplesDivisorSection_subschemeι (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ)
    (a : Fin N) :
    E.multiplesDivisorSection P N a ≫ (E.multiplesDivisor P N).subschemeι =
      (P ^ (a.val + 1)).left :=
  IsClosedImmersion.lift_fac _ _ _

/-- Each `multiplesDivisorSection E P N a` is a section of `[P] + [2P] + ⋯ + [NP]` over `S`. -/
@[reassoc]
theorem multiplesDivisorSection_comp (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ)
    (a : Fin N) :
    E.multiplesDivisorSection P N a ≫
      ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) = 𝟙 S := by
  rw [← Category.assoc, multiplesDivisorSection_subschemeι, left_comp_structureMap]

/-- The support of the divisor `[P] + [2P] + ⋯ + [NP]` is the union of the images of the sections
`P, 2P, …, NP`. -/
theorem coe_support_multiplesDivisor (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) :
    ((E.multiplesDivisor P N).support : Set E.carrier) =
      ⋃ a < N, Set.range (P ^ (a + 1)).left := by
  ext
  simp [multiplesDivisor_eq_pointsDivisor, coe_support_pointsDivisor, Fin.exists_iff]

/-- Over a field, every point of `E` on the divisor `[P] + ⋯ + [NP]` is one of `P, 2P, …, NP`. -/
theorem exists_eq_pow_of_mem_support_multiplesDivisor {K : Type u} [Field K]
    {E : EllipticCurveGeom (Spec (.of K))}
    {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {N : ℕ}
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)
    (p : Spec (.of K)) (hx : x.left p ∈ ((E.multiplesDivisor P N).support : Set E.carrier)) :
    ∃ a < N, x = P ^ (a + 1) := by
  rw [coe_support_multiplesDivisor] at hx
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨a, ha, q, hq⟩ := hx
  rw [Subsingleton.elim (α := Spec (.of K)) q p] at hq
  exact ⟨a, ha, (left_apply_eq_iff_eq _ _ _).mp hq.symm⟩

/-! ### Translating divisors of points -/

/-- **Translating the divisor of a point.** Left translation `y ↦ Q * y` on `E` pulls the divisor
`[x]` of an `S`-point `x` back to the divisor `[Q⁻¹ * x]`. -/
theorem ker_comap_leftTranslation_hom (Q x : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    x.left.ker.comap (leftTranslation Q).hom.left = (Q⁻¹ * x).left.ker := by
  have := x.left.isClosedImmersion_of_comp_eq_id (f := E.structureMap) (Over.w _)
  refine (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (g := 𝟙 _) ?_).symm
  refine IsPullback.of_vert_isIso ⟨?_⟩
  rw [Category.id_comp, ← Over.comp_left, comp_leftTranslation_hom,
    toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, mul_inv_cancel_left]

/-- If `P` has exact order `N`, translation by `-P` carries the divisor `[P] + ⋯ + [NP]` onto
itself. -/
private theorem IsOfExactOrder.comap_leftTranslation_inv
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ} (h : E.IsOfExactOrder P N) (hN : N ≠ 0) :
    (E.multiplesDivisor P N).comap (leftTranslation P).inv.left = E.multiplesDivisor P N := by
  obtain ⟨_, _⟩ := h
  let i : Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
      Over.mk E.structureMap := Over.homMk (E.multiplesDivisor P N).subschemeι
  have : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (E.multiplesDivisor P N).subschemeι)
  have hi : i.left.ker = E.multiplesDivisor P N := Scheme.IdealSheafData.ker_subschemeι _
  -- `P` is a point of the subgroup scheme `D`, through the lift `closedImmersionOverLift i P hP`.
  have hP : i.left.ker ≤ P.left.ker := by
    simpa only [hi, zero_add, pow_one] using multiplesDivisor_le_ker (P := P) (a := 0) (by omega)
  have hp : closedImmersionOverLift i P hP ≫ i = P := closedImmersionOverLift_comp i P hP
  -- Translations by the points `P` and `-P` of `D` carry `D` into itself.
  have h₁ := GroupScheme.ker_comap_leftTranslation_le i (closedImmersionOverLift i P hP)
  have h₂ := GroupScheme.ker_comap_leftTranslation_le i (closedImmersionOverLift i P hP)⁻¹
  rw [hp] at h₁
  rw [GrpObj.inv_comp, hp, ← leftTranslation_inv] at h₂
  rw [← hi]
  refine le_antisymm h₂ ?_
  calc i.left.ker
      = i.left.ker.comap ((leftTranslation P).inv ≫ (leftTranslation P).hom).left := by
        rw [Iso.inv_hom_id, Over.id_left, Scheme.IdealSheafData.comap_id]
    _ = (i.left.ker.comap (leftTranslation P).hom.left).comap (leftTranslation P).inv.left := by
        rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
    _ ≤ i.left.ker.comap (leftTranslation P).inv.left := Scheme.IdealSheafData.comap_mono _ h₁

/-! ### Points of exact order `N` are killed by `N` -/

/-- **A point of exact order `N` is killed by `N`** (Katz–Mazur, §1.4): if the divisor
`[P] + [2P] + ⋯ + [NP]` is a subgroup scheme of `E`, then `NP = 0`. -/
theorem IsOfExactOrder.pow_eq_one {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ}
    (h : E.IsOfExactOrder P N) : P ^ N = 1 := by
  obtain _ | n := N
  · exact pow_zero P
  -- Both `D + [(n + 1 + 1)P]` and `D + [P]` are `[P] + ⋯ + [(n + 1 + 1)P]`: the second because
  -- translation by `-P` carries `D` to `[2P] + ⋯ + [(n + 1 + 1)P]`.
  have hcancel : E.multiplesDivisor P (n + 1) * Scheme.Hom.ker (Y := E.carrier)
      (P ^ (n + 1 + 1)).left =
      E.multiplesDivisor P (n + 1) * Scheme.Hom.ker (Y := E.carrier) (P ^ (0 + 1)).left := by
    conv_rhs => rw [← h.comap_leftTranslation_inv (Nat.succ_ne_zero n), multiplesDivisor,
      Scheme.IdealSheafData.comap_prod]
    simp only [leftTranslation_inv, ker_comap_leftTranslation_hom, inv_inv, ← pow_succ']
    rw [multiplesDivisor, ← Finset.prod_range_succ, Finset.prod_range_succ']
  -- Cancel the effective Cartier divisor `D`; a section of the separated morphism `E ⟶ S` is
  -- determined by its ideal sheaf, so `[(n + 1 + 1)P] = [P]` gives `(n + 1 + 1)P = P`.
  have hker := ((isRelativeEffectiveCartier_multiplesDivisor P (n + 1)).isEffectiveCartier
    ).mul_left_cancel hcancel
  rw [Scheme.Hom.ker_eq_ker_iff_of_comp_eq_id (f := E.structureMap) _ _ (Over.w _) (Over.w _)]
    at hker
  have hpow : P ^ (n + 1 + 1) = P ^ (0 + 1) := Over.OverMorphism.ext hker
  rwa [pow_succ, zero_add, pow_one, mul_eq_right] at hpow

/-- **A point of exact order `N` is killed by multiplication by `N`**: `[N] P = 0`. Equivalently
(`EllipticCurveGeom.exists_comp_torsionι_iff`), `P` is an `S`-point of the `N`-torsion `E[N]`. -/
theorem IsOfExactOrder.comp_mulBy_eq_one {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ}
    (h : E.IsOfExactOrder P N) : P ≫ E.mulBy N = 1 := by
  rw [EllipticCurveGeom.comp_mulBy, zpow_natCast, h.pow_eq_one]

/-! ### Multiplication by units modulo `N` -/

/-- For `N ≠ 0` and a homomorphism `φ : ℤ/Nℤ → E(S)`, the multiples divisor of the image of
any generator is the divisor of the whole family `φ`, counted with multiplicities. -/
theorem multiplesDivisor_eq_pointsDivisor_of_isUnit {N : ℕ} [NeZero N]
    (φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    {a : ZMod N} (ha : IsUnit a) :
    E.multiplesDivisor (φ (.ofAdd a)) N = E.pointsDivisor φ := by
  -- The permutation i ↦ (i + 1) * a starts the multiples at 1 and changes the generator.
  let e := ((Equiv.addRight (1 : ZMod N)).trans ha.unit.mulRight).trans Multiplicative.ofAdd
  rw [← E.pointsDivisor_comp_equiv φ e, pointsDivisor_def, multiplesDivisor,
    ← ZMod.prod_val_eq_prod_range (n := N)]
  simp [e, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

/-- Multiplication by any integer prime to `N` preserves the divisor `[P] + ⋯ + [NP]` of a
point killed by `N`. -/
theorem multiplesDivisor_zpow {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ}
    (hP : P ^ N = 1) {m : ℤ} (hm : IsUnit (m : ZMod N)) :
    E.multiplesDivisor (P ^ m) N = E.multiplesDivisor P N := by
  by_cases hN : N = 0
  · simp [hN]
  have : NeZero N := ⟨hN⟩
  let φ := zmodLift P hP (fun _ ↦ Group.isUnit P)
  simpa only [φ, zmodLift_ofAdd_intCast, zmodLift_ofAdd_one] using
    (multiplesDivisor_eq_pointsDivisor_of_isUnit φ hm).trans
      (multiplesDivisor_eq_pointsDivisor_of_isUnit φ isUnit_one).symm

/-- Multiplication by any integer prime to `N` preserves Drinfeld exact order `N`. -/
theorem IsOfExactOrder.zpow {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ}
    (h : E.IsOfExactOrder P N) {m : ℤ} (hm : IsUnit (m : ZMod N)) :
    E.IsOfExactOrder (P ^ m) N :=
  h.of_multiplesDivisor_eq (multiplesDivisor_zpow h.pow_eq_one hm)

/-- **Points with the same multiples divisor over a field.** Let `P` be a point over a field killed
by `N ≠ 0`. A point `Q` satisfies `[Q] + ⋯ + [NQ] = [P] + ⋯ + [NP]` exactly when `Q = aP` for a unit
`a` of `ℤ/Nℤ`. If `P` has exact order `N`, these are the points generating the same subgroup as `P`.
The characteristic of the field may divide `N`. -/
theorem multiplesDivisor_eq_iff {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
    {P Q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {N : ℕ} [NeZero N]
    (hP : P ^ N = 1) :
    E.multiplesDivisor Q N = E.multiplesDivisor P N ↔
      ∃ a : (ZMod N)ˣ, Q = P ^ (a.val.cast : ℤ) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  -- a point on the divisor of `R` is a multiple of `R`
  have key {R R' : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap}
      (h : E.multiplesDivisor R' N = E.multiplesDivisor R N) :
      Subgroup.zpowers R' ≤ Subgroup.zpowers R := by
    obtain ⟨a, -, ha⟩ := exists_eq_pow_of_mem_support_multiplesDivisor (P := R) (N := N) R' p <| by
      rw [← h, coe_support_multiplesDivisor]
      exact Set.mem_iUnion₂.2 ⟨0, NeZero.pos N, p, by simp⟩
    exact Subgroup.zpowers_le.2 (ha ▸ Subgroup.npow_mem_zpowers R (a + 1))
  refine ⟨fun h ↦ (Subgroup.zpowers_eq_zpowers_iff_exists_units hP).1
    (le_antisymm (key h) (key h.symm)), ?_⟩
  rintro ⟨a, rfl⟩
  exact multiplesDivisor_zpow hP (by simp)

/-! ### Exact order one -/

/-- **The points of exact order one**: an `S`-point of `E` has exact order one exactly when it is
the zero section. The divisor `[0]` is the trivial subgroup scheme of `E`. -/
@[simp high]
theorem isOfExactOrder_one_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} :
    E.IsOfExactOrder P 1 ↔ P = 1 := by
  refine ⟨fun h ↦ by simpa using h.pow_eq_one, ?_⟩
  rintro rfl
  have hD : E.multiplesDivisor 1 1 = E.zero.ker := by simp
  let i : Over.mk ((E.multiplesDivisor 1 1).subschemeι ≫ E.structureMap) ⟶
      Over.mk E.structureMap := Over.homMk (E.multiplesDivisor 1 1).subschemeι
  have : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (E.multiplesDivisor 1 1).subschemeι)
  have hi : i.left.ker = E.zero.ker := (Scheme.IdealSheafData.ker_subschemeι _).trans hD
  -- The inclusion of `[0]` factors through the zero section, so it is the zero homomorphism.
  have hi₁ : i = 1 := by
    have hle : E.zero.ker ≤ i.left.ker := hi.ge
    have key : (IsClosedImmersion.lift E.zero i.left hle ≫ E.zero) ≫ E.structureMap ≫ E.zero =
        IsClosedImmersion.lift E.zero i.left hle ≫ E.zero := by
      rw [Category.assoc, E.zero_comp_assoc]
    rw [IsClosedImmersion.lift_fac] at key
    ext1
    rw [hom_one_left]
    -- The structure morphism of the closed subscheme `[0]` is `i.left ≫ E.structureMap`.
    exact key.symm.trans (Category.assoc _ _ _).symm
  -- Every morphism to `E` which is the zero homomorphism vanishes on `[0]`.
  have hone {Z : Over S} (f : Z ⟶ Over.mk E.structureMap) (hf : f = 1) :
      i.left.ker ≤ f.left.ker := by
    rw [hi, hf, hom_one_left]
    exact Scheme.Hom.le_ker_comp _ _
  refine (GroupScheme.exists_grpObj_isMonHom_iff_ker_le i).mpr ⟨hone _ ?_, hone _ ?_, hone _ ?_⟩
  · rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  · rw [← lift_fst_comp_snd_comp, ← Hom.mul_def, hi₁, MonObj.comp_one, MonObj.comp_one,
      _root_.one_mul]
  · rw [← Hom.inv_def, hi₁, inv_one]

/-! ### Base change -/

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier}
  {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

/-- **The divisor `[P] + ⋯ + [NP]` commutes with base change**: for the base change `P'` of an
`S`-point `P` of `E`, the divisor `[P'] + ⋯ + [NP']` on `E'` is the inverse image along `g` of the
divisor `[P] + ⋯ + [NP]` on `E`. -/
theorem multiplesDivisor_pointsPullback (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) :
    E'.multiplesDivisor (pointsPullback hg h0 P) N = (E.multiplesDivisor P N).comap g := by
  simp only [multiplesDivisor_eq_pointsDivisor, ← pointsDivisor_pointsPullback hg h0,
    Function.comp_def, map_pow]

include h0 in
/-- The divisor `[P'] + ⋯ + [NP']` of a point `P'` of a base change of `E` is the inverse image,
along `toBaseChangeSelf`, of the divisor `[P] + ⋯ + [NP]` of the universal point `P`. -/
theorem comap_toBaseChangeSelf_multiplesDivisor_universalPoint
    (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) (N : ℕ) :
    ((E.baseChange E.structureMap).multiplesDivisor E.universalPoint N).comap
      (toBaseChangeSelf hg P') = E'.multiplesDivisor P' N := by
  rw [← multiplesDivisor_pointsPullback (isPullback_toBaseChangeSelf hg P')
    (zero_toBaseChangeSelf hg h0 P'), pointsPullback_universalPoint hg h0 P']

/-- **Points of exact order `N` are stable under base change** (Katz–Mazur, §1.4): if an `S`-point
`P` of `E` has exact order `N`, then so does its base change, the `S'`-point `P'` of `E'`. -/
theorem IsOfExactOrder.pointsPullback {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ}
    (h : E.IsOfExactOrder P N) : E'.IsOfExactOrder (pointsPullback hg h0 P) N := by
  apply (isOfExactOrder_iff_of_multiplesDivisor_eq (multiplesDivisor_pointsPullback hg h0 P N)).mpr
  exact exists_grpObj_isMonHom_comap hg h0 _ (isOfExactOrder_def.mp h)

end BaseChange

section BaseChangeOver

variable (E) {T : Scheme.{u}}

open scoped Obj in
/-- **Exact order after base change.** The base change along `f : T ⟶ S` of an `S`-point `P` of
`E` has exact order `N` exactly when the base change along `f` of the divisor
`[P] + [2P] + ⋯ + [NP]` carries a group law for which the base change of its inclusion into `E` is
a homomorphism, that is, when it is a subgroup scheme of the base change of `E`. -/
theorem isOfExactOrder_pointsPullback_baseChange_iff (f : T ⟶ S)
    (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (N : ℕ) :
    (E.baseChange f).IsOfExactOrder (pointsPullback (E.isPullback_baseChange f) (by simp) P) N ↔
      ∃ _ : GrpObj ((Over.pullback f).obj
          (Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap))),
        IsMonHom ((Over.pullback f).map (Over.homMk (E.multiplesDivisor P N).subschemeι :
          Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶
            Over.mk E.structureMap)) := by
  set D := E.multiplesDivisor P N
  set g := (E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f
  have hg : IsPullback g (E.baseChange f).structureMap E.structureMap f :=
    E.isPullback_baseChange f
  have h0 : (E.baseChange f).zero ≫ g = f ≫ E.zero := by simp [g]
  -- The closed subscheme `V(D.comap g)` of the base change is the base change of `V(D)`.
  have hD := D.isPullback_subschemeMap_comap E.structureMap hg
  let ε : Over.mk ((D.comap g).subschemeι ≫ (E.baseChange f).structureMap) ≅
      (Over.pullback f).obj (Over.mk (D.subschemeι ≫ E.structureMap)) :=
    Over.isoMk hD.isoPullback (by simp)
  let e := E.baseChangeOverIso f
  let i : Over.mk ((D.comap g).subschemeι ≫ (E.baseChange f).structureMap) ⟶
      Over.mk (E.baseChange f).structureMap := Over.homMk (D.comap g).subschemeι
  have hε : ε.hom ≫ (Over.pullback f).map
      (Over.homMk D.subschemeι : Over.mk (D.subschemeι ≫ E.structureMap) ⟶
        Over.mk E.structureMap) = i ≫ e.hom := by
    ext1
    apply pullback.hom_ext <;> simp [ε, e, i, g]
  rw [← Iso.exists_grpObj_isMonHom_iff ε hε]
  rw [isOfExactOrder_iff_of_multiplesDivisor_eq (multiplesDivisor_pointsPullback hg h0 P N)]
  -- Composition with the isomorphism of group schemes `e` does not change the homomorphisms.
  refine ⟨fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ⟨inferInstance, ?_⟩⟩
  -- The goal displays the `let`-bound inclusion `i` unfolded; restate it through `i` to rewrite.
  change IsMonHom i
  rw [show i = (i ≫ e.hom) ≫ e.inv by simp]
  infer_instance

end BaseChangeOver

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
