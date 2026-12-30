/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FiniteField.Frobenius
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Basic
import TauCeti.FieldTheory.Finite.Polynomial

/-!
# Points of abelian varieties over the extensions of a finite field

Let `A` be an abelian variety over a finite field `K` with `q` elements, with Frobenius
endomorphism `π`. On the points of `A` with values in a `K`-algebra, `π` acts through the
arithmetic Frobenius `x ↦ x ^ q` of the algebra. So for an extension `L / K` of degree `r` embedded
in a domain `Ω`, the points over `L` are the points over `Ω` fixed by `π ^ r`, that is
`A(L) = ker (1 - π ^ r)` inside `A(Ω)`, and every point over an algebraic extension of `K` is fixed
by some positive power of `π`.

The group `A(L)` is finite, and its order is the degree of the isogeny `1 - π ^ r`. Indeed,
after base change to `L` this isogeny is, up to sign, the Lang map `F - 1` of `A_L`, whose degree
is the number of `L`-rational points (`TauCeti.GroupScheme.isogenyOfDegree_langMap`). The order
therefore depends only on `r`; it is the point count `A.toOver.hom.pointCount r` of the scheme `A`.
The count for `d` divides the count for `r` when `d ∣ r`, because `A(L)` is a subgroup of `A(M)` for
`L ⊆ M`. The counts are the same for isogenous abelian varieties, because an isogeny intertwines the
Frobenius endomorphisms.

## Main results

* `AbelianVariety.Points.mapHom_frobenius_pow`: `π ^ n` acts on `A(L)` as the `n`-th power of the
  arithmetic Frobenius of `L`.
* `AbelianVariety.Points.range_map_eq_ker_mapHom_one_sub_frobenius_pow`: `A(L)` is the kernel of
  `1 - π ^ r` on `A(Ω)`, for `L ⊆ Ω` of degree `r` over `K`.
* `AbelianVariety.Points.exists_mapHom_frobenius_pow_eq_self`: a point over an algebraic extension
  of `K` is fixed by `π ^ r` for some `r ≠ 0`.
* `AbelianVariety.natCard_points_eq_deg_one_sub_frobenius_pow`: `#A(L) = deg (1 - π ^ r)`, for `L`
  of degree `r` over `K`.
* `AbelianVariety.natCard_points_eq_pointCount`: `#A(L)` is the point count of the scheme `A` at the
  degree of `L`.
* `AbelianVariety.isIsogeny_one_sub_frobenius_pow`: `1 - π ^ r` is an isogeny for `r ≠ 0`.
* `AbelianVariety.pointCount_dvd_pointCount`: the number of points over the extension of degree
  `d` divides the number of points over the extension of degree `r`, if `d ∣ r` and `r ≠ 0`.
* `AbelianVariety.IsIsogeny.natCard_points_eq`: isogenous abelian varieties have the same number of
  points over every finite field containing the ground field.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter II, §1, Theorem 1.1 and its proof.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

local instance [Finite K] : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩

/-! ### The action of Frobenius on points -/

namespace Points

variable {A : AbelianVariety K}

/-- **Powers of Frobenius on points.** For an abelian variety `A` over a finite field `K` with `q`
elements and a commutative `K`-algebra `L`, the `n`-th power of the Frobenius endomorphism of `A`
acts on `A(L)` through the `K`-algebra endomorphism `x ↦ x ^ (q ^ n)` of `L`. -/
@[simp]
theorem mapHom_frobenius_pow [Fintype K] {L : Type u} [CommRing L] [Algebra K L] (n : ℕ) :
    (mapHom L (A.frobenius ^ n).toHom : A.Points L →+ A.Points L) =
      map (_root_.FiniteField.frobeniusAlgHom K L ^ n) := by
  refine AddMonoidHom.ext fun P ↦ Additive.toMul.injective ?_
  rw [toMul_mapHom, End.toOverHom_pow, frobenius_toOverHom,
    Scheme.comp_qPowerFrobeniusOver_pow_eq_specOverMap_comp, toMul_map]

/-- **Frobenius on points.** The Frobenius endomorphism of an abelian variety `A` over a finite
field `K` with `q` elements acts on `A(L)` through the `K`-algebra endomorphism `x ↦ x ^ q` of
`L`. -/
@[simp]
theorem mapHom_frobenius [Fintype K] {L : Type u} [CommRing L] [Algebra K L] :
    (mapHom L A.frobenius.toHom : A.Points L →+ A.Points L) =
      map (_root_.FiniteField.frobeniusAlgHom K L) := by
  simpa only [pow_one] using mapHom_frobenius_pow (A := A) (L := L) 1

variable [Finite K]

/-- Every point of `A` with values in an algebraic extension of a finite field `K`, such as an
algebraic closure, is fixed by some positive power of the Frobenius endomorphism. -/
theorem exists_mapHom_frobenius_pow_eq_self {Ω : Type u} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (P : A.Points Ω) :
    ∃ r ≠ 0, mapHom Ω (A.frobenius ^ r).toHom P = P := by
  obtain ⟨r, hr, h⟩ := Scheme.exists_comp_qPowerFrobeniusOver_pow_eq_self K _
    (FiniteField.natCard_eq_ringChar_pow_log K) Ω P.toMul
  refine ⟨r, hr, Additive.toMul.injective ?_⟩
  rwa [toMul_mapHom, End.toOverHom_pow, frobenius_toOverHom]

variable {L Ω : Type u} [Field L] [Algebra K L] [Module.Finite K L] [CommRing Ω] [IsDomain Ω]
  [Algebra K Ω]

/-- For an extension `L` of degree `r` of a finite field `K`, embedded in a domain `Ω`, a point of
`A` over `Ω` is defined over `L` exactly when it is fixed by the `r`-th power of the Frobenius
endomorphism. -/
theorem mem_range_map_iff_mapHom_frobenius_pow_eq_self (j : L →ₐ[K] Ω) {P : A.Points Ω} :
    P ∈ (map j : A.Points L →+ A.Points Ω).range ↔
      mapHom Ω (A.frobenius ^ Module.finrank K L).toHom P = P := by
  rw [← Additive.toMul.injective.eq_iff, toMul_mapHom, End.toOverHom_pow, frobenius_toOverHom,
    ← Scheme.exists_specOverMap_comp_eq_iff_comp_qPowerFrobeniusOver_pow_eq_self K _ _ L j]
  simp only [AddMonoidHom.mem_range, Additive.ofMul.surjective.exists,
    ← Additive.toMul.injective.eq_iff, toMul_map, toMul_ofMul]

/-- **`A(L)` is the kernel of `1 - π ^ r`.** For an extension `L` of degree `r` of a finite field
`K`, embedded in a domain `Ω`, the subgroup `A(L)` of `A(Ω)` is the kernel of `1 - π ^ r`, where `π`
is the Frobenius endomorphism of `A`. -/
theorem range_map_eq_ker_mapHom_one_sub_frobenius_pow (j : L →ₐ[K] Ω) :
    (map j : A.Points L →+ A.Points Ω).range =
      (mapHom Ω (1 - A.frobenius ^ Module.finrank K L).toHom).ker := by
  ext P
  have h : mapHom Ω (1 - A.frobenius ^ Module.finrank K L).toHom P =
      P - mapHom Ω (A.frobenius ^ Module.finrank K L).toHom P := by simp
  rw [mem_range_map_iff_mapHom_frobenius_pow_eq_self, AddMonoidHom.mem_ker, h, sub_eq_zero, eq_comm]

end Points

/-- An abelian variety has finitely many points with values in a finite field. -/
instance Points.finite {A : AbelianVariety K} {L : Type u} [Field L] [Finite L] [Algebra K L] :
    Finite (A.Points L) :=
  have := Scheme.Hom.finite_over_hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) A.toOver
  .of_equiv _ Additive.ofMul

/-! ### The number of points -/

section Finite

variable [Finite K] (A : AbelianVariety K)

/-- The case `L = K` of `natCard_points_eq_deg_one_sub_frobenius_pow`: the endomorphism `π - 1` is
the Lang map of `A`, whose degree is the number of rational points. -/
private theorem natCard_points_self_eq_deg_one_sub_frobenius :
    Nat.card (A.Points K) = deg (1 - A.frobenius).toHom := by
  have hK := FiniteField.natCard_eq_ringChar_pow_log K
  let G := CommGrp.mk A.toOver
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  -- The Lang map needs these properties of the structure morphism of `A`, stated for `G`.
  have : LocallyOfFinitePresentation G.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation A.toOver.hom)
  have : QuasiCompact G.X.hom := inferInstanceAs (QuasiCompact A.toOver.hom)
  have : GeometricallyConnected G.X.hom := inferInstanceAs (GeometricallyConnected A.toOver.hom)
  have hf : (A.frobenius - 1).toHom.hom = GroupScheme.langMap K _ hK G := by
    apply CommGrp.hom_ext
    rw [GroupScheme.langMap_hom_hom_hom, ← CommGrp.forget₂Grp_map_hom,
      ← toOverHom_eq_forget₂Grp_map]
    simp only [End.toHom_sub, Hom.toOverHom_div, frobenius_toOverHom, End.toHom_one,
      Hom.toOverHom_id]
  have h := GroupScheme.isogenyOfDegree_langMap K _ hK G
  rw [← hf] at h
  have hneg : deg (1 - A.frobenius).toHom = deg (A.frobenius - 1).toHom := by
    rw [← neg_sub, End.toHom_neg, deg_inv]
  rw [hneg,
    ((isIsogeny_iff_groupScheme_isIsogeny _).mpr h.isIsogeny).deg_eq_groupScheme_degree s,
    h.degree_eq, Points, Spec.map_algebraMap_self]
  -- Both sides now count the morphisms `Spec K ⟶ A` over `Spec K`; `Additive` is a type synonym.
  rfl

/-- **The number of points of an abelian variety over a finite field.** Let `A` be an abelian
variety over a finite field `K` with Frobenius endomorphism `π`, and `L` an extension of `K` of
degree `r`. The number of points of `A` over `L` is the degree of `1 - π ^ r`. -/
theorem natCard_points_eq_deg_one_sub_frobenius_pow (L : Type u) [Field L] [Algebra K L]
    [Module.Finite K L] :
    Nat.card (A.Points L) = deg (1 - A.frobenius ^ Module.finrank K L).toHom := by
  have : Finite L := Module.finite_of_finite K
  have h : End.baseChange A L (1 - A.frobenius ^ Module.finrank K L) =
      1 - (A.baseChange L).frobenius := by simp [frobenius_baseChange]
  rw [← deg_baseChange _ L, ← End.toHom_baseChange, h,
    ← natCard_points_self_eq_deg_one_sub_frobenius]
  exact Nat.card_congr (Points.baseChangeEquiv A L L).symm.toEquiv

/-- The number of points of `A` over a finite extension `L` of the finite ground field is the point
count of the scheme `A` at the degree of `L`. In particular it depends only on this degree. -/
theorem natCard_points_eq_pointCount (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] :
    Nat.card (A.Points L) = A.toOver.hom.pointCount (Module.finrank K L) := by
  rw [natCard_points_eq_numberOfRationalPoints, Scheme.Hom.pointCount_eq_numberOfRationalPoints]

/-- For `r ≠ 0`, the number of points of `A` over the extension of degree `r` of the finite ground
field is the degree of `1 - π ^ r`, where `π` is the Frobenius endomorphism. In positive dimension
this fails for `r = 0`: the point count is then the number of rational points by convention, while
the zero endomorphism `1 - π ^ 0` has degree `0`. -/
theorem pointCount_eq_deg_one_sub_frobenius_pow {r : ℕ} (hr : r ≠ 0) :
    A.toOver.hom.pointCount r = deg (1 - A.frobenius ^ r).toHom := by
  rw [Scheme.Hom.pointCount_def, ← natCard_points_eq_numberOfRationalPoints,
    natCard_points_eq_deg_one_sub_frobenius_pow, finrank_splittingField_X_pow_card_pow_sub_X hr]

/-- The point counts of an abelian variety over a finite field are positive. -/
theorem pointCount_pos (r : ℕ) : 0 < A.toOver.hom.pointCount r := by
  rw [Scheme.Hom.pointCount_def, ← natCard_points_eq_numberOfRationalPoints]
  exact Nat.card_pos

/-- For `r ≠ 0` the endomorphism `1 - π ^ r` of an abelian variety over a finite field, where `π` is
the Frobenius endomorphism, is an isogeny. -/
theorem isIsogeny_one_sub_frobenius_pow {r : ℕ} (hr : r ≠ 0) :
    IsIsogeny (1 - A.frobenius ^ r).toHom := by
  refine not_not.mp ((deg_eq_zero_iff _).not.mp ?_)
  exact pointCount_eq_deg_one_sub_frobenius_pow A hr ▸ (A.pointCount_pos r).ne'

end Finite

/-- If `d` divides `r ≠ 0`, the number of points of `A` over the extension of degree `d` of the
finite ground field divides the number of points over the extension of degree `r`. Over an infinite
ground field both counts are the number of `K`-points. -/
theorem pointCount_dvd_pointCount (A : AbelianVariety K) {d r : ℕ} (hdr : d ∣ r) (hr : r ≠ 0) :
    A.toOver.hom.pointCount d ∣ A.toOver.hom.pointCount r := by
  rcases finite_or_infinite K with _ | _
  · simp only [Scheme.Hom.pointCount_def, ← natCard_points_eq_numberOfRationalPoints]
    -- The extension of degree `d` embeds in the extension of degree `r`.
    obtain ⟨j⟩ := _root_.FiniteField.nonempty_algHom_of_finrank_dvd (F := K)
      (K := (X ^ Nat.card K ^ d - X : K[X]).SplittingField)
      (L := (X ^ Nat.card K ^ r - X : K[X]).SplittingField) <| by
        rwa [finrank_splittingField_X_pow_card_pow_sub_X hr,
          finrank_splittingField_X_pow_card_pow_sub_X (ne_zero_of_dvd_ne_zero hr hdr)]
    exact Points.natCard_dvd_natCard j j.injective
  · have h : Nat.card K ^ d = Nat.card K ^ r := by
      rw [Nat.card_eq_zero_of_infinite, zero_pow (ne_zero_of_dvd_ne_zero hr hdr), zero_pow hr]
    rw [Scheme.Hom.pointCount_def, Scheme.Hom.pointCount_def, h]

/-! ### Isogeny invariance -/

variable {A B : AbelianVariety K} {f : A ⟶ B}

/-- **Isogenous abelian varieties have the same number of points over every finite field** `L`
containing the ground field. -/
theorem IsIsogeny.natCard_points_eq (hf : IsIsogeny f) (L : Type u) [Field L] [Algebra K L]
    [Finite L] : Nat.card (A.Points L) = Nat.card (B.Points L) := by
  rw [← Nat.card_congr (Points.baseChangeEquiv A L L).toEquiv,
    ← Nat.card_congr (Points.baseChangeEquiv B L L).toEquiv,
    natCard_points_self_eq_deg_one_sub_frobenius, natCard_points_self_eq_deg_one_sub_frobenius]
  refine (hf.baseChange L).deg_eq_of_comp_eq_comp ?_
  simp [frobenius_naturality]

/-- Isogenous abelian varieties over a finite field have the same point counts. -/
theorem IsIsogeny.pointCount_eq [Finite K] (hf : IsIsogeny f) (r : ℕ) :
    A.toOver.hom.pointCount r = B.toOver.hom.pointCount r := by
  simp only [Scheme.Hom.pointCount_def, ← natCard_points_eq_numberOfRationalPoints]
  exact hf.natCard_points_eq _

end TauCeti.AlgebraicGeometry.AbelianVariety
