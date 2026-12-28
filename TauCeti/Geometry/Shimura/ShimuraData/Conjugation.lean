/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Level

/-!
# Conjugation of a pure Shimura datum by a rational point

Let `(G, X)` be a pure Shimura datum. Conjugation by a rational point `q ∈ G(ℚ)` is an automorphism
of the group `G` over `ℚ`. It sends `x ∈ X` to `q x`, so it is an automorphism of the datum. On
`G(ℚ)` and on `G(𝔸_f)` it is conjugation by `q` and by the diagonal image of `q`.

The points `[x, a]` and `[q x, q a]` of the Shimura variety of `(G, X)` are equal. Applying a
functorial construction to the automorphism attached to `q` therefore compares its values at the two
representatives of one point.

## Main definitions

* `TauCeti.Shimura.PureDatum.conj q`: conjugation by `q` as a morphism `(G, X) ⟶ (G, X)`.

## Main results

* `TauCeti.Shimura.PureDatum.conj_mapPoint`: conjugation by `q` sends `x` to `q x`.
* `TauCeti.Shimura.PureDatum.conj_mapFiniteAdelicPoints`: the map on finite adelic points.
* `TauCeti.Shimura.PureDatum.conj_mul`: conjugation by `q q'` is conjugation by `q'` followed by
  conjugation by `q`.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Shimura.PureDatum

noncomputable section

variable {D : PureDatum}

/-- The action of a rational point on `X` in terms of the coordinate map of conjugation by it. -/
private theorem coe_rational_smul (q : D.RationalPoints) (x : D.Point) :
    (q • x).val = baseChangeMap (K := ℝ) (D.G.obj.obj.innerConjugationIso q).hom ≫ x.val := by
  have h := baseChangeMap_smul (S := ℝ) q (𝟙 D.G.obj.obj)
  rw [_root_.CommHopfAlgCat.smul_hom_def, Category.comp_id, ← baseChangeFunctor_map,
    ← baseChangeFunctor_map, CategoryTheory.Functor.map_id, Category.comp_id,
    baseChangeFunctor_map] at h
  let _ := _root_.CommHopfAlgCat.instMulActionHom
    (H := baseChange (K := ℝ) D.G.obj.obj) (L := CommHopfAlgCat.of ℝ DeligneTorus.S)
  rw [rational_smul_def, h, ← _root_.CommHopfAlgCat.smul_hom_def]
  exact MulAction.orbitRel.Quotient.orbit.coe_smul

/-- **Conjugation by a rational point** `q ∈ G(ℚ)`, as a morphism of data `(G, X) ⟶ (G, X)`. -/
def conj (q : D.RationalPoints) : D ⟶ D where
  comap := (D.G.obj.obj.innerConjugationIso q).hom
  map_X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty D.Point)
    rw [ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ x, baseChangeFunctor_map,
      ← coe_rational_smul]
    exact (q • x).property

/-- The coordinate map of conjugation by `q` is the inner automorphism of the coordinate algebra. -/
@[simp]
theorem conj_comap (q : D.RationalPoints) :
    (conj q).comap = (D.G.obj.obj.innerConjugationIso q).hom := (rfl)

/-- Conjugation by `q` sends the point `x` of `X` to `q x`. -/
@[simp]
theorem conj_mapPoint (q : D.RationalPoints) (x : D.Point) : (conj q).mapPoint x = q • x :=
  Subtype.ext <| by
    rw [Hom.coe_mapPoint, conj_comap, baseChangeFunctor_map, ← coe_rational_smul]

/-- On rational points, conjugation by `q` is `q' ↦ q q' q⁻¹`. -/
@[simp]
theorem conj_mapRationalPoints (q q' : D.RationalPoints) :
    (conj q).mapRationalPoints q' = q * q' * q⁻¹ := by
  rw [Hom.mapRationalPoints_apply, conj_comap, _root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self]

/-- On finite adelic points, conjugation by `q` is conjugation by the diagonal image of `q`. -/
@[simp]
theorem conj_mapFiniteAdelicPoints (q : D.RationalPoints) (a : D.FiniteAdelicPoints) :
    (conj q).mapFiniteAdelicPoints a = AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj q * a *
      (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj q)⁻¹ := by
  rw [Hom.mapFiniteAdelicPoints_apply, conj_comap,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv, AdelicPoints.finiteDiagonal_def]

/-- Conjugation by `1` is the identity. -/
@[simp]
theorem conj_one : conj (1 : D.RationalPoints) = 𝟙 D :=
  hom_ext <| by simp

/-- Conjugation by `q q'` is conjugation by `q'` followed by conjugation by `q`. -/
theorem conj_mul (q q' : D.RationalPoints) : conj (q * q') = conj q' ≫ conj q :=
  hom_ext <| by
    rw [conj_comap, comp_comap, conj_comap, conj_comap,
      _root_.CommHopfAlgCat.innerConjugationIso_mul, Iso.trans_hom]

/-- Conjugation by `q` is an isomorphism of data. -/
instance (q : D.RationalPoints) : IsIso (conj q) :=
  ⟨conj q⁻¹, by rw [← conj_mul, inv_mul_cancel, conj_one],
    by rw [← conj_mul, mul_inv_cancel, conj_one]⟩

/-- The inverse of conjugation by `q` is conjugation by `q⁻¹`. -/
@[simp]
theorem inv_conj (q : D.RationalPoints) : inv (conj q) = conj q⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id <| by rw [← conj_mul, inv_mul_cancel, conj_one]

end

end TauCeti.Shimura.PureDatum
