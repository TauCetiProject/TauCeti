/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf

/-!
# Derivations kill the functions from the Frobenius twist

Let `π : X ⟶ S` be a morphism of schemes with `p = 0` on `S` for a prime `p`. Every derivation of
`𝒪_X` over `S` kills the functions pulled back along the relative Frobenius `F : X ⟶ X^{(p)}`.
In particular these functions have zero differential in `Ω¹_{X/S}`. No smoothness is assumed.

By base change of relative differentials it suffices to check functions coming from `X` along
the first projection. Their pullbacks along `F` are `p`-th powers.

## Main results

* `PresheafOfModulesOfCommRing.Derivation'.d_relativeFrobenius_app_eq_zero`: vanishing over
  an arbitrary base scheme.
* `AlgebraicGeometry.Scheme.Modules.Derivation.d_relativeFrobenius_app_eq_zero`: the specialization
  to derivations over a ring.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.PresheafOfModulesOfCommRing

variable {X S : Scheme.{u}} {π : X ⟶ S} {M : X.Modules}

private lemma d_app_eq_zero_of_eq_frobenius
    (D : Derivation' (R := X.presheaf) M.val π.inverseImageStructurePresheafHom)
    {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {φ : X ⟶ X} (hφ : φ = X.frobenius p hX) (U : X.Opens) (a : Γ(X, U)) :
    D.d (X := op (φ ⁻¹ᵁ U)) (φ.app U a) = 0 := by
  subst hφ
  rw [Hom.app_eq_appLE, frobenius_appLE_apply]
  exact PresheafOfModulesOfCommRing.Derivation.d_pow_eq_zero_of_natCast_eq_zero D
    (natCast_app_eq_zero hX _) _

/-- Relative derivations over a scheme of characteristic `p` kill functions pulled back
along the relative Frobenius. -/
@[simp]
theorem _root_.PresheafOfModulesOfCommRing.Derivation'.d_relativeFrobenius_app_eq_zero
    (D : Derivation' (R := X.presheaf) M.val π.inverseImageStructurePresheafHom)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)
    (V : (pullback π (S.frobenius p hS)).Opens) (b : Γ(pullback π (S.frobenius p hS), V)) :
    D.d (X := op (π.relativeFrobenius p hS ⁻¹ᵁ V))
      ((π.relativeFrobenius p hS).app V b) = 0 :=
  D.d_app_eq_zero_of_isPullback (IsPullback.of_hasPullback π (S.frobenius p hS))
    (π.relativeFrobenius p hS) (fun U a ↦
      d_app_eq_zero_of_eq_frobenius D _ (π.relativeFrobenius_fst p hS) U a)
    V b (π.relativeFrobenius_snd p hS)

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]

local notation "f" => X ↘ Spec (CommRingCat.of R)

/-- An `R`-derivation kills functions pulled back along the relative Frobenius over `Spec R`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.Derivation.d_relativeFrobenius_app_eq_zero
    (D : M.Derivation R) (p : ℕ) [Fact p.Prime] (hR : (p : Γ(Spec (.of R), ⊤)) = 0)
    (V : (pullback f ((Spec (.of R)).frobenius p hR)).Opens)
    (b : Γ(pullback f ((Spec (.of R)).frobenius p hR), V)) :
    D.d (X := op ((f).relativeFrobenius p hR ⁻¹ᵁ V))
      (((f).relativeFrobenius p hR).app V b) = 0 :=
  (Scheme.derivationOverSpecEquiv_symm_apply_d X R D _).symm.trans
    (((Scheme.derivationOverSpecEquiv X R M).symm D).d_relativeFrobenius_app_eq_zero p hR V b)

end TauCeti.AlgebraicGeometry
