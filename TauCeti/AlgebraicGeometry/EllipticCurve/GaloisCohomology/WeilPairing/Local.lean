/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Brauer
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Kummer
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.FiniteModule

/-!
# Local Tate duality for elliptic torsion and isogeny kernels

For an elliptic curve over a nonarchimedean local field `K`, with `m` invertible in `K`, cup
product along the Weil pairing followed by the local invariant gives a perfect pairing

`H¹(K, E[m]) × H¹(K, E[m]) → ℤ/m`.

Likewise, for an isogeny `φ : E₁ → E₂` over `K` of degree `n` invertible in `K`, cup product along
the isogeny Weil pairing `e_φ : E₁[φ] × E₂[φ̂] → μ_n` (`TauCeti.Isogeny.kerCoeffWeilPairing`)
followed by the local invariant gives a perfect pairing

`H¹(K, E₁[φ]) × H¹(K, E₂[φ̂]) → ℤ/n`.

Here perfection is stated as bijectivity of the curried map: every additive character of
`H¹(K, E[m])`, respectively of `H¹(K, E₂[φ̂])`, is pairing with a unique class. This is the
finite-coefficient duality used to study annihilators of local Kummer images; for an isogeny it is
the local duality between the local conditions of `Sel_φ` and `Sel_φ̂` in Cassels' comparison of
these Selmer groups. The image of the Kummer map `E(K) → H¹(K, E[m])` is isotropic for the first
pairing (`WeierstrassCurve.localTateWeilPairing_kummerMap_kummerMap_eq_zero`); orthogonality of
the Kummer images of an isogeny and of its dual is a further result.

No assumption that `K` contains the torsion or the roots of unity is required. In mixed
characteristic, `m` and `n` may be divisible by the residue characteristic.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Theorem 2.1.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.1 and X.4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
  (m : ℕ) (hm : IsUnit (m : K))

/-- Cup product along the Weil pairing followed by the local invariant, valued in `ℤ/m`. -/
def localTateWeilPairing : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) →+
    H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) →+ ZMod m :=
  (AddMonoidHom.compHom (explicitH2MuEquivZMod K hm).toAddMonoidHom).comp
    (W.torsionH1WeilPairing m hm)

/-- The local pairing is the local invariant of the Weil cup product. -/
@[simp]
theorem localTateWeilPairing_apply (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    W.localTateWeilPairing m hm a b =
      explicitH2MuEquivZMod K hm (W.torsionH1WeilPairing m hm a b) :=
  (rfl)

/-- The local Tate pairing, embedded in `ℚ/ℤ` by `k ↦ k/m`, is the Brauer invariant of the
Weil cup product. The exponent need only be invertible in the field, not in its residue field. -/
theorem toRatAddCircle_localTateWeilPairing
    (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    ZMod.toRatAddCircle m (W.localTateWeilPairing m hm a b) =
      invMap K (W.torsionWeilBrauerPairing m hm a b) := by
  rw [W.localTateWeilPairing_apply m hm, W.torsionWeilBrauerPairing_apply m hm]
  exact toRatAddCircle_explicitH2MuEquivZMod K hm _

/-- Pointwise comparison between `localTateWeilPairing` and `dualityMap1`, transporting the second
argument by `explicitCoeff1` along `W.torsionCoeffWeilDual m hm` and the output by
`explicitH2MuEquivZMod`. -/
theorem localTateWeilPairing_eq_dualityMap1
    (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    haveI := hm.neZero_natCast
    W.localTateWeilPairing m hm a b =
      explicitH2MuEquivZMod K hm
        (dualityMap1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (KummerCoeff K m) a
          (explicitCoeff1 _ _ (W.torsionCoeffWeilDual m hm) continuous_of_discreteTopology b)) := by
  rw [localTateWeilPairing_apply, torsionH1WeilPairing_eq_dualityMap1]

/-- **Perfect local Tate duality for `E[m]`.** Pairing with a class gives a bijection from
`H¹(K, E[m])` to its additive characters with values in `ℤ/m`. -/
theorem localTateWeilPairing_bijective : Function.Bijective (W.localTateWeilPairing m hm) := by
  have := hm.neZero_natCast
  apply AddMonoidHom.bijective_of_bijective_pairing
    (dualityMap1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (KummerCoeff K m))
    (W.localTateWeilPairing m hm) (AddMonoidHom.id _)
    (explicitCoeff1 _ _ (W.torsionCoeffWeilDual m hm) continuous_of_discreteTopology)
    (explicitH2MuEquivZMod K hm).toAddMonoidHom
    Function.bijective_id (explicitCoeff1_bijective _ _ (W.torsionCoeffWeilDual_bijective m hm))
    (explicitH2MuEquivZMod K hm).bijective
    (dualityMap1_kummerCoeff_bijective hm (W.TorsionCoeff m)
      fun P ↦ AddSubgroup.torsionBy.nsmul P)
  intro a b
  simpa only [AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom] using
    W.localTateWeilPairing_eq_dualityMap1 m hm a b

/-- **The local Kummer image is isotropic for local Tate duality**: the local Tate pairing of the
Kummer classes of two points of `E(K)` vanishes. -/
theorem localTateWeilPairing_kummerMap_kummerMap_eq_zero [DecidableEq K]
    (P Q : W.toAffine.Point) :
    W.localTateWeilPairing m hm (W.kummerMap m hm P) (W.kummerMap m hm Q) = 0 := by
  rw [localTateWeilPairing_apply, torsionH1WeilPairing_kummerMap_kummerMap_eq_zero, map_zero]

end WeierstrassCurve

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology TauCeti.ClassFieldTheory Hom

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (hn : IsUnit (φ.degree : K))

/-- Cup product along the isogeny Weil pairing followed by the local invariant, valued in
`ℤ/n` for `n = deg φ`. -/
def localTateKerWeilPairing : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff →+
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff →+ ZMod φ.degree :=
  (AddMonoidHom.compHom (explicitH2MuEquivZMod K hn).toAddMonoidHom).comp
    (φ.kerH1WeilPairing hn)

/-- The local pairing is the local invariant of the isogeny Weil cup product. -/
@[simp]
theorem localTateKerWeilPairing_apply (a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.localTateKerWeilPairing hn a b =
      explicitH2MuEquivZMod K hn (φ.kerH1WeilPairing hn a b) :=
  (rfl)

/-- The local isogeny Tate pairing, embedded in `ℚ/ℤ` by `k ↦ k/n`, is the local invariant
of the Brauer-valued isogeny Weil cup product. The residue characteristic may divide `n`. -/
theorem toRatAddCircle_localTateKerWeilPairing
    (a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    ZMod.toRatAddCircle φ.degree (φ.localTateKerWeilPairing hn a b) =
      invMap K (φ.kerWeilBrauerPairing hn a b) := by
  rw [localTateKerWeilPairing_apply, kerWeilBrauerPairing_apply]
  exact toRatAddCircle_explicitH2MuEquivZMod K hn _

/-- The local Tate pairings are compatible with inclusion into degree-torsion and
projection onto the dual kernel. No restriction on the residue characteristic is needed. -/
theorem localTateKerWeilPairing_explicitCoeff1_torsionCoeffToDualKerCoeff
    (a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (b : H1 (AbsoluteGaloisGroup K) (W₁.TorsionCoeff φ.degree)) :
    φ.localTateKerWeilPairing hn a
        (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology b) =
      W₁.localTateWeilPairing φ.degree hn
        (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology a) b := by
  simp only [localTateKerWeilPairing_apply, localTateWeilPairing_apply,
    kerH1WeilPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]

/-- Pointwise comparison between `localTateKerWeilPairing` and `dualityMap1`, transporting the
second argument by `explicitCoeff1` along `φ.kerCoeffWeilDual hn` and the output by
`explicitH2MuEquivZMod`. -/
theorem localTateKerWeilPairing_eq_dualityMap1
    (a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.localTateKerWeilPairing hn a b =
      explicitH2MuEquivZMod K hn
        (dualityMap1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff (KummerCoeff K φ.degree) a
          (explicitCoeff1 _ _ (φ.kerCoeffWeilDual hn) continuous_of_discreteTopology b)) := by
  rw [localTateKerWeilPairing_apply, kerH1WeilPairing_eq_dualityMap1]

/-- **Perfect local Tate duality for the kernels of an isogeny and of its dual.** Pairing with a
class gives a bijection from `H¹(K, E₁[φ])` to the additive characters of `H¹(K, E₂[φ̂])` with
values in `ℤ/n`, `n = deg φ`. -/
theorem localTateKerWeilPairing_bijective :
    Function.Bijective (φ.localTateKerWeilPairing hn) := by
  have := hn.neZero_natCast
  apply AddMonoidHom.bijective_of_bijective_pairing
    (dualityMap1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff (KummerCoeff K φ.degree))
    (φ.localTateKerWeilPairing hn) (AddMonoidHom.id _)
    (explicitCoeff1 _ _ (φ.kerCoeffWeilDual hn) continuous_of_discreteTopology)
    (explicitH2MuEquivZMod K hn).toAddMonoidHom Function.bijective_id
    (explicitCoeff1_bijective _ _ (φ.kerCoeffWeilDual_bijective hn))
    (explicitH2MuEquivZMod K hn).bijective
    (dualityMap1_kummerCoeff_bijective hn (ofIsogeny φ).KerCoeff φ.degree_nsmul_kerCoeff_eq_zero)
  intro a b
  simpa only [AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom] using
    φ.localTateKerWeilPairing_eq_dualityMap1 hn a b

end TauCeti.Isogeny

end
