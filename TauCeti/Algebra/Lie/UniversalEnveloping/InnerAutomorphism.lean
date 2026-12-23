/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Nilpotent
import TauCeti.RingTheory.Derivation.LeibnizExp

/-!
# Inner automorphisms fix the centre of the enveloping algebra

An automorphism of a Lie algebra `L` induces an automorphism of the universal enveloping algebra
`U(L)`. If the automorphism is inner, that is, a product of exponentials `exp (ad x)` with `ad x`
nilpotent (`TauCeti.intLieAlgebra`), then it fixes the centre `Z(U(L))` pointwise.

A locally nilpotent derivation `D` of `L` extends to a locally nilpotent derivation `Dᵁ` of `U(L)`,
and the automorphism of `U(L)` induced by `exp D` is `exp Dᵁ`, since both are multiplicative and
agree on `L`. For `D = ad x` the extension is `⁅ι x, -⁆`, which kills the centre.

An automorphism that is not inner may move the centre: for `L = K` abelian of dimension one,
`U(L) = K[X]` is its own centre, and `x ↦ -x` induces `X ↦ -X`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.map_taylorExp`: the endomorphism of `U(L)` induced by the
  exponential of a locally nilpotent derivation `D` is the exponential of the derivation extending
  `D`.
* `TauCeti.UniversalEnvelopingAlgebra.map_eq_self_of_mem_intLieAlgebra`: inner automorphisms of `L`
  fix the centre of `U(L)` pointwise.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §2.3,
  where `Int L` is introduced.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.UniversalEnvelopingAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

/-- The derivation of `U(L)` extending `ad x` is `⁅ι x, -⁆`. -/
theorem envelopingDerivation_ad (x : L) :
    envelopingDerivation K L (LieDerivation.ad K L x) =
      innerDerivation K (_root_.UniversalEnvelopingAlgebra.ι K x) :=
  derivation_ext K L fun y ↦ by
    rw [envelopingDerivation_ι, coe_innerDerivation, LieAlgebra.ad_apply, ← LieHom.map_lie]
    simp

/-- **Exponentials of derivations extend to the enveloping algebra.** The endomorphism of `U(L)`
induced by the exponential of a locally nilpotent derivation `D` of `L` is the exponential of the
derivation of `U(L)` extending `D`. -/
theorem map_taylorExp [Module ℚ L] [Module ℚ U] (D : LieDerivation K L L)
    (hD : ∀ x, ∃ n, D^[n] x = 0) (u : U) :
    map K (D.taylorExp hD).toLieHom u =
      Module.End.locallyNilpotentExp (envelopingDerivation K L D : Module.End K U)
        (exists_envelopingDerivation_pow_apply_eq_zero K L D
          (by simpa only [pow_apply_eq_iterate, LieDerivation.coeFn_coe] using hD)) u := by
  have hD' : ∀ x, ∃ n, (D.toLinearMap ^ n) x = 0 := by
    simpa only [pow_apply_eq_iterate, LieDerivation.coeFn_coe] using hD
  induction u using UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [map_ι, LieEquiv.coe_toLieHom, LieDerivation.taylorExp_apply_eq_locallyNilpotentExp]
    exact Module.End.map_locallyNilpotentExp _ hD' _ (_root_.UniversalEnvelopingAlgebra.ι K)
      (fun y ↦ (envelopingDerivation_ι K L D y).symm) x
  | algebraMap r =>
    rw [AlgHom.commutes, Module.End.locallyNilpotentExp_apply_eq_sum _ _ (k := 1)
      (by simp [derivationLieAlgebra.map_algebraMap])]
    simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, ha, hb,
      Module.End.locallyNilpotentExp_mul_of_leibniz (envelopingDerivation_mul K L D)]

variable [LieAlgebra ℚ L] [Algebra ℚ K]

/-- **The automorphism `exp (ad x)` fixes the centre of the enveloping algebra**, for `x` with
locally nilpotent `ad x`. -/
theorem map_expAd_eq_self_of_mem_center {x : L}
    (hx : ∀ y, ∃ n, ((LieAlgebra.ad K L x) ^ n) y = 0) {u : U}
    (hu : u ∈ Subalgebra.center K U) : map K (expAd x hx).toLieHom u = u := by
  let _ : Module ℚ U := Module.compHom U (algebraMap ℚ K)
  have hx' : ∀ y, ∃ n, (LieDerivation.ad K L x)^[n] y = 0 := by
    have hc : ⇑(LieDerivation.ad K L x) = ⇑(LieAlgebra.ad K L x) := funext fun y ↦ by simp
    simpa only [hc, ← pow_apply_eq_iterate] using hx
  have h : expAd x hx = (LieDerivation.ad K L x).taylorExp hx' := LieEquiv.ext fun y ↦ by
    have hc : ⇑(LieDerivation.ad K L x) = ⇑(LieAlgebra.ad K L x) := funext fun y ↦ by simp
    obtain ⟨n, hn⟩ := hx y
    rw [expAd_apply_eq_sum hx hn, LieDerivation.taylorExp_apply_eq_sum _ _ (n := n)
      (by rwa [hc, ← pow_apply_eq_iterate])]
    simp only [hc, pow_apply_eq_iterate]
  rw [h, map_taylorExp, Module.End.locallyNilpotentExp_apply_eq_sum _ _ (k := 1)
    (by rw [envelopingDerivation_ad, pow_one, coe_innerDerivation, LieAlgebra.ad_apply, ← lie_skew,
      (mem_center_iff_forall_lie_ι K L).1 hu, neg_zero])]
  simp

/-- **Inner automorphisms fix the centre of the enveloping algebra pointwise.** If the endomorphism
`f` of `L` is given by an element of `Int L`, then the induced endomorphism of `U(L)` fixes every
central element. -/
theorem map_eq_self_of_mem_intLieAlgebra {g : LinearMap.GeneralLinearGroup K L}
    (hg : g ∈ intLieAlgebra K L) {f : L →ₗ⁅K⁆ L} (hf : ∀ x, f x = g • x) {u : U}
    (hu : u ∈ Subalgebra.center K U) : map K f u = u := by
  -- The elements of `GL(L)` that act on `L` by such endomorphisms and fix the centre form a group.
  have key : ∀ g (hg : g ∈ intLieAlgebra K L),
      map K (intLieAlgebraLieEquiv ⟨g, hg⟩).toLieHom u = u := fun g hg ↦ by
    induction hg using intLieAlgebra_induction with
    | expAd x hx =>
      rw [intLieAlgebraLieEquiv_expAd x hx]
      exact map_expAd_eq_self_of_mem_center _ hu
    | one =>
      have h : (intLieAlgebraLieEquiv ⟨1, one_mem _⟩ : L ≃ₗ⁅K⁆ L).toLieHom = LieHom.id :=
        LieHom.ext fun x ↦ by simp
      rw [h, map_id, AlgHom.id_apply]
    | mul g h hg hh ihg ihh =>
      have h : (intLieAlgebraLieEquiv ⟨g * h, mul_mem hg hh⟩).toLieHom =
          (intLieAlgebraLieEquiv ⟨g, hg⟩).toLieHom.comp (intLieAlgebraLieEquiv ⟨h, hh⟩).toLieHom :=
        LieHom.ext fun x ↦ by simp [mul_smul]
      rw [h, map_comp, AlgHom.comp_apply, ihh, ihg]
    | inv g hg ih =>
      have h : (intLieAlgebraLieEquiv ⟨g⁻¹, inv_mem hg⟩).toLieHom.comp
          (intLieAlgebraLieEquiv ⟨g, hg⟩).toLieHom = LieHom.id := LieHom.ext fun x ↦ by simp
      conv_lhs => rw [← ih, ← AlgHom.comp_apply, ← map_comp, h, map_id, AlgHom.id_apply]
  rw [show f = (intLieAlgebraLieEquiv ⟨g, hg⟩).toLieHom from LieHom.ext fun x ↦ by simp [hf]]
  exact key g hg

end TauCeti.UniversalEnvelopingAlgebra
