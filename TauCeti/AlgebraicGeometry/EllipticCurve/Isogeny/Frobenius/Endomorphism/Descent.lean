/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ordinary
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Geometric
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Descent

/-!
# Frobenius descent of ordinary elliptic endomorphisms

`WeierstrassCurve.baseChangeEndEquivOfIsOrdinary` identifies endomorphism rings by base change
along arbitrary extensions of finite fields. It uses `WeierstrassCurve.mul_comm_of_isOrdinary`
and `TauCeti.Isogeny.existsUnique_map_eq_iff_baseChangeFrobenius_comp_eq`. Its specialization
`WeierstrassCurve.geometricEndEquivOfIsOrdinary` compares with the separable closure. See
[J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.3.
-/

public section

open TauCeti.Isogeny
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [ExpChar F p]
  (W : WeierstrassCurve F) [W.IsElliptic]
  (K : Type*) [Field K] [Algebra F K]

/-- Base change identifies the endomorphism rings of an ordinary elliptic curve over a
finite field and over any extension (Silverman V.3). -/
noncomputable def baseChangeEndEquivOfIsOrdinary (hW : W.IsOrdinary p) :
    Hom W.toAffine W.toAffine ≃+* Hom (W⁄K).toAffine (W⁄K).toAffine :=
  let V := W.toAffine.map (algebraMap F K)
  RingEquiv.ofBijective (S := Hom V V) (Hom.mapRingHom (algebraMap F K)) <| by
    constructor
    · intro f g hfg
      apply Hom.map_injective (algebraMap F K)
      simpa only [Hom.mapRingHom_apply] using hfg
    · intro f
      rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
      · exact ⟨0, map_zero _⟩
      have : ExpChar K p :=
        expChar_of_injective_algebraMap (algebraMap F K).injective p
      have hgeom := (W.isOrdinary_baseChange_iff K).mpr hW
      let V' := (W⁄K).toAffine
      let π : TauCeti.Isogeny V' V' := baseChangeFrobenius K W.toAffine
      let χ : TauCeti.Isogeny V' V' := φ
      have hcomm := (W.baseChange K).mul_comm_of_isOrdinary hgeom
        (Hom.ofIsogeny π) (Hom.ofIsogeny χ)
      rw [Hom.mul_def, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny,
        Hom.ofIsogeny_comp_ofIsogeny] at hcomm
      obtain ⟨ψ, hψ, -⟩ := existsUnique_map_eq_iff_baseChangeFrobenius_comp_eq.mpr
        (Hom.ofIsogeny_injective hcomm)
      have hmap : ψ.map (algebraMap F K) = φ := hψ
      exact ⟨Hom.ofIsogeny ψ, by rw [Hom.mapRingHom_apply, Hom.ofIsogeny_map, hmap]⟩

/-- The ordinary endomorphism comparison acts by base change. -/
@[simp]
theorem baseChangeEndEquivOfIsOrdinary_apply (hW : W.IsOrdinary p)
    (f : Hom W.toAffine W.toAffine) :
    W.baseChangeEndEquivOfIsOrdinary K hW f = f.map (algebraMap F K) :=
  (RingEquiv.ofBijective_apply _ _ _).trans (Hom.mapRingHom_apply _ _)

/-- Descending a base-changed endomorphism recovers the original endomorphism. -/
@[simp↓] -- Cancel before simp rewrites the coefficient map for a concrete extension.
theorem baseChangeEndEquivOfIsOrdinary_symm_map (hW : W.IsOrdinary p)
    (f : Hom W.toAffine W.toAffine) :
    (W.baseChangeEndEquivOfIsOrdinary K hW).symm (f.map (algebraMap F K)) = f := by
  simpa only [baseChangeEndEquivOfIsOrdinary_apply] using
    (W.baseChangeEndEquivOfIsOrdinary K hW).symm_apply_apply f

/-- Base change identifies the rational and geometric endomorphism rings of an ordinary
elliptic curve over a finite field (Silverman V.3). -/
noncomputable abbrev geometricEndEquivOfIsOrdinary (hW : W.IsOrdinary p) :
    Hom W.toAffine W.toAffine ≃+* W.GeometricEnd :=
  W.baseChangeEndEquivOfIsOrdinary (SeparableClosure F) hW

end WeierstrassCurve

end
