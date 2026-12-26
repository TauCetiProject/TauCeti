/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback

/-!
# Functions from the Frobenius twist have zero differential

Let `R` be a ring in which the prime `p` vanishes, let `X` be a scheme over `Spec R`, and let
`F : X ⟶ X^{(p)}` be its relative Frobenius. The functions on `X` pulled back along `F` have zero
differential in `Ω¹_{X/R}`. No smoothness is assumed.

The functions pulled back from the twist are locally sums of products of `p`-th powers and
functions from `Spec R`. The proof uses instead that `Ω¹` of the twist is the pullback of
`Ω¹_{X/R}`.

## Main results

* `TauCeti.AlgebraicGeometry.universalDerivation_d_app_eq_zero_of_isPullback`: for a base change
  `X'` of `X`, a morphism `F : Y ⟶ X'` pulls back all functions to functions with zero differential
  if this holds for the functions that come from `X`.
* `TauCeti.AlgebraicGeometry.universalDerivation_d_pow_eq_zero`: `p`-th powers have zero
  differential if `p` vanishes on the scheme.
* `TauCeti.AlgebraicGeometry.universalDerivation_d_relativeFrobenius_app`: functions pulled back
  along the relative Frobenius have zero differential.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X X' Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))] [Y.Over (Spec (.of S))] {g : X' ⟶ X}

/-- Let `X'` be the base change of the `R`-scheme `X` to `S`, with projection `g`, and let
`F : Y ⟶ X'` be a morphism over `S`. If the functions on `Y` that come from `X` along `F ≫ g` have
zero differential in `Ω¹_{Y/S}`, then so do all functions that come from `X'` along `F`. -/
theorem universalDerivation_d_app_eq_zero_of_isPullback
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (F : Y ⟶ X') [F.IsOver (Spec (.of S))]
    (hF : ∀ (U : X.Opens) (a : Γ(X, U)),
      (Y.universalDerivation S).d (X := op ((F ≫ g) ⁻¹ᵁ U)) ((F ≫ g).app U a) = 0)
    (V : X'.Opens) (b : Γ(X', V)) :
    (Y.universalDerivation S).d (X := op (F ⁻¹ᵁ V)) (F.app V b) = 0 := by
  let D := pushforwardDerivation S F (Y.universalDerivation S)
  let ψ := (X'.relativeDifferentialsHomEquiv S _).symm D
  have hψ (W : X'.Opens) (c : Γ(X', W)) : ψ.app W ((X'.universalDerivation S).d (X := op W) c) =
      (Y.universalDerivation S).d (X := op (F ⁻¹ᵁ W)) (F.app W c) :=
    (X'.relativeDifferentialsHomEquiv_symm_app_d S D c).trans (pushforwardDerivation_d S F _ W c)
  have := isIso_relativeDifferentialsPullbackHom H
  have hz {Z : Scheme.{u}} (M N : Z.Modules) (W : Z.Opens) (x : Γ(M, W)) :
      (0 : M ⟶ N).app W x = 0 := by
    rw [Modules.Hom.zero_app]
    exact zero_apply _
  have h0 : ψ = 0 := by
    rw [← cancel_epi (relativeDifferentialsPullbackHom H.toCommSq), comp_zero]
    apply pullback_relativeDifferentials_hom_ext
    intro U a
    rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      relativeDifferentialsPullbackHom_app_pullbackSections_d, hψ]
    exact (hF U a).trans (hz ((Modules.pullback g).obj (X.relativeDifferentials R))
      ((Modules.pushforward F).obj (Y.relativeDifferentials S)) (g ⁻¹ᵁ U) _).symm
  exact (hψ V b).symm.trans (by rw [h0]; exact hz _ _ _ _)

end BaseChange

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

local notation "π" => X ↘ Spec (CommRingCat.of R)

/-- If the integer `p` vanishes on the `R`-scheme `X`, then `p`-th powers of functions have zero
differential in `Ω¹_{X/R}`. -/
theorem universalDerivation_d_pow_eq_zero {p : ℕ} (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens)
    (a : Γ(X, U)) :
    (X.universalDerivation R).d (X := op U) (a ^ p) = 0 := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U
  let := Modules.sectionsBaseModule R (X.relativeDifferentials R) U
  let δ : Derivation R Γ(X, U) Γ(X.relativeDifferentials R, U) :=
    (X.universalDerivation R).app (op U)
  refine (δ.leibniz_pow a p).trans ?_
  rw [← Nat.cast_smul_eq_nsmul Γ(X, U), natCast_app_eq_zero hX]
  exact zero_smul _ _

private lemma universalDerivation_d_app_eq_zero_of_eq_frobenius {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {φ : X ⟶ X} (hφ : φ = X.frobenius p hX) (U : X.Opens) (a : Γ(X, U)) :
    (X.universalDerivation R).d (X := op (φ ⁻¹ᵁ U)) (φ.app U a) = 0 := by
  subst hφ
  rw [Hom.app_eq_appLE, frobenius_appLE_apply]
  exact universalDerivation_d_pow_eq_zero R X hX _ _

/-- Let the prime `p` vanish in `R`. The functions on the `R`-scheme `X` pulled back from its
Frobenius twist along the relative Frobenius have zero differential in `Ω¹_{X/R}`. -/
theorem universalDerivation_d_relativeFrobenius_app (p : ℕ) [Fact p.Prime]
    (hR : (p : Γ(Spec (.of R), ⊤)) = 0)
    (V : (pullback π ((Spec (.of R)).frobenius p hR)).Opens)
    (b : Γ(pullback π ((Spec (.of R)).frobenius p hR), V)) :
    (X.universalDerivation R).d (X := op ((π).relativeFrobenius p hR ⁻¹ᵁ V))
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
  exact universalDerivation_d_app_eq_zero_of_isPullback H F (fun U a ↦
    universalDerivation_d_app_eq_zero_of_eq_frobenius R X _
      (Hom.relativeFrobenius_fst _ p hR) U a) V b

end TauCeti.AlgebraicGeometry
