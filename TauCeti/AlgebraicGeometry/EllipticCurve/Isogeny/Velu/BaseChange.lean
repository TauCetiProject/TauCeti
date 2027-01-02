/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TrivialBaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Pointed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Differential

/-!
# Vélu quotients under extension of the field

Let `φ : F → K` be a homomorphism of fields, `E` an elliptic curve over `F` with a marked point, and
`Φ` a finite subgroup of `E(F)`. Vélu's quotient of `E_K` by the image of `Φ` is the base change of
`E / Φ`, up to a change of variables with scaling factor `1`: both are targets of isogenies with the
same kernel which preserve the invariant differentials.

The subgroups in Vélu's construction consist of points of the trivial base change `E⁄F`, so images
are taken under `WeierstrassCurve.Affine.Point.mapAlongBaseChangeSelfHom`.

## Main results

* `TauCeti.PointedWeierstrassCurve.exists_smul_veluQuotient_eq_map`: quotients by finite subgroups
  commute with extension of the field.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny

namespace TauCeti.PointedWeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (φ : F →+* K)

/-- **Quotients by finite subgroups commute with extension of the field**, up to a change of
variables with scaling factor `1`. -/
theorem exists_smul_veluQuotient_eq_map (X : PointedWeierstrassCurve F) [X.curve.IsElliptic]
    (Φ : AddSubgroup (X.curve⁄F).toAffine.Point) [Finite Φ]
    {Ψ : AddSubgroup ((X.curve.map φ)⁄K).toAffine.Point} [Finite Ψ]
    (hΨ : Φ.map (Point.mapAlongBaseChangeSelfHom φ X.curve) = Ψ) :
    ∃ D : VariableChange K, D.u = 1 ∧
      D • (X.map φ φ.injective).veluQuotient Ψ = (X.veluQuotient Φ).map φ φ.injective := by
  let ν := veluIsogeny X.curve.toAffine Φ
  have hν : Nat.card ν.ker = ν.degree := by rw [ker_veluIsogeny, degree_veluIsogeny]
  have hcard : Nat.card Ψ = Nat.card Φ := by
    rw [← hΨ, AddSubgroup.card_map_of_injective (Point.mapAlongBaseChangeSelfHom_injective φ _)]
  have hker : (ν.map φ).ker = Ψ := by
    have h := ker_eq_map_ker_pointMapHom ν
    rw [ker_veluIsogeny] at h
    rw [ker_eq_map_ker_pointMapHom, ker_pointMapHom_map ν φ hν, ← hΨ,
      ← congrArg (AddSubgroup.map _) h.symm, AddSubgroup.map_map, AddSubgroup.map_map]
    congr 1
    ext P
    simp
  obtain ⟨D, hD, h⟩ := exists_smul_veluQuotient_eq
    (X := X.map φ φ.injective) (Φ := Ψ) (φ := ν.map φ) (c := 1)
    hker
    (by rw [degree_map, hcard]; exact (degree_veluIsogeny _ Φ).symm)
    (by
      rw [Units.val_one, ← map_one φ]
      exact map_pullbackDifferential_invariantDifferential_eq_smul ν φ
        (by rw [one_smul]; exact pullbackDifferential_veluIsogeny_invariantDifferential _ Φ))
  refine ⟨D, hD, h.trans (mk_inj.mpr ?_)⟩
  rw [← Hom.ofIsogeny_map, Hom.pointMap_map]
  -- the marked point of `X / Φ` is the image of that of `X` under `ν`, by definition
  rfl

end TauCeti.PointedWeierstrassCurve

end
