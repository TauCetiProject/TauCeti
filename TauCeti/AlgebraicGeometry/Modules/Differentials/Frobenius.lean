/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.RingTheory.Derivation.Basic

/-!
# Derivations kill the functions from the Frobenius twist

Let `R` be a ring in which the prime `p` vanishes, let `X` be a scheme over `Spec R`, and let
`F : X ⟶ X^{(p)}` be its relative Frobenius. Every `R`-derivation of `𝒪_X` with values in an
`𝒪_X`-module kills the functions on `X` pulled back along `F`. In particular these functions have
zero differential in `Ω¹_{X/R}`. No smoothness is assumed.

The functions pulled back from the twist are locally sums of products of `p`-th powers and
functions from `Spec R`. The proof uses instead that `Ω¹` of the twist is the pullback of
`Ω¹_{X/R}`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Derivation.d_pow_eq_zero`: a derivation kills `p`-th powers if
  `p` vanishes on the scheme.
* `AlgebraicGeometry.Scheme.Modules.Derivation.d_relativeFrobenius_app_eq_zero`: a derivation kills
  the functions pulled back along the relative Frobenius.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {M : X.Modules}

local notation "π" => X ↘ Spec (CommRingCat.of R)

/-- If the integer `p` vanishes on the `R`-scheme `X`, then every derivation of `𝒪_X` kills the
`p`-th powers of functions. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Derivation.d_pow_eq_zero (D : M.Derivation R)
    {p : ℕ} (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens) (a : Γ(X, U)) :
    D.d (X := op U) (a ^ p) = 0 := by
  let δ : Derivation ℤ Γ(X, U) Γ(M, U) :=
    .mk' (D.d (X := op U)).toIntLinearMap fun a b ↦ D.d_mul a b
  have hδ (b : Γ(X, U)) : δ b = D.d (X := op U) b := by
    simp only [δ, Derivation.coe_mk', AddMonoidHom.coe_toIntLinearMap]
  rw [← hδ]
  exact δ.map_pow_eq_zero_of_natCast_eq_zero (natCast_app_eq_zero hX U) a

private lemma d_app_eq_zero_of_eq_frobenius (D : M.Derivation R) {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {φ : X ⟶ X} (hφ : φ = X.frobenius p hX) (U : X.Opens) (a : Γ(X, U)) :
    D.d (X := op (φ ⁻¹ᵁ U)) (φ.app U a) = 0 := by
  subst hφ
  rw [Hom.app_eq_appLE, frobenius_appLE_apply]
  exact D.d_pow_eq_zero hX _ _

/-- Let the prime `p` vanish in `R`. Every derivation of `𝒪_X` over `R` kills the functions pulled
back from the Frobenius twist of `X` along the relative Frobenius. For the universal derivation this
says that they have zero differential in `Ω¹_{X/R}`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.Derivation.d_relativeFrobenius_app_eq_zero
    (D : M.Derivation R) (p : ℕ) [Fact p.Prime] (hR : (p : Γ(Spec (.of R), ⊤)) = 0)
    (V : (pullback π ((Spec (.of R)).frobenius p hR)).Opens)
    (b : Γ(pullback π ((Spec (.of R)).frobenius p hR), V)) :
    D.d (X := op ((π).relativeFrobenius p hR ⁻¹ᵁ V))
      (((π).relativeFrobenius p hR).app V b) = 0 := by
  have hp : (p : CommRingCat.of R) = 0 := by
    simpa using congr((ΓSpecIso (.of R)).hom $hR)
  let T := pullback π ((Spec (.of R)).frobenius p hR)
  let : T.Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
  let F : X ⟶ T := (π).relativeFrobenius p hR
  have : F.IsOver (Spec (.of R)) := ⟨Hom.relativeFrobenius_snd _ p hR⟩
  -- The twist is the base change along the Frobenius of `R`, viewed as an algebra structure.
  let : Algebra R R := (powRingHom (CommRingCat.of R) p hp).toAlgebra
  have H : IsPullback (pullback.fst _ _ : T ⟶ X) (T ↘ Spec (.of R)) π
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    rw [RingHom.algebraMap_toAlgebra, Spec_map_powRingHom _ hp]
    exact IsPullback.of_hasPullback _ _
  exact D.d_app_eq_zero_of_isPullback H F (fun U a ↦
    d_app_eq_zero_of_eq_frobenius D _ (Hom.relativeFrobenius_fst _ p hR) U a) V b

end TauCeti.AlgebraicGeometry
