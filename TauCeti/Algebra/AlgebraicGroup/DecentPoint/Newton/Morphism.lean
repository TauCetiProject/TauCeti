/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BreveCentralizer
import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Slopes
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Centralizer

/-!
# The Newton morphism of a decent point

Let `L` be an extension of a field `E` with an automorphism `σ`, let `π ∈ Lˣ` be fixed by `σ`, and
let `G` be an affine group over `E` with coordinate ring `H`. A point `b ∈ G(L)` is decent of period
`r` with cocharacter `l` if `b σ(b) ⋯ σ^(r-1)(b) = l(π)` and `σ^r` fixes `l`
(`TauCeti.IsDecentPoint`). This file shows that `l` is then `r ν_b`, for the Newton morphism `ν_b`
of `b` (`TauCeti.SlopeProtorus.newtonHom`), whenever the latter is defined. In particular `r ν_b` is
a cocharacter.

So if `π` comes from `E`, the central element `(r ν_b)(π)` of the `σ`-centralizer `J_b(E)` is
the norm `b σ(b) ⋯ σ^(r-1)(b)`.

## Main results

* `TauCeti.IsDecentPoint.character_one_comp_eq`: `l = r ν_b`.
* `TauCeti.IsDecentPoint.character_one_comp_eq_maxUnramifiedCompletion_newtonHom`: `l = r ν_b` over
  the completed maximal unramified extension of a nonarchimedean local field, where `ν_b` exists for
  every `b`.
* `TauCeti.IsDecentPoint.eq_trivialCocharacter_iff_newtonHom_eq`: `l` is trivial exactly when
  `ν_b` is. Over the completed maximal unramified extension this is
  `TauCeti.IsDecentPoint.eq_trivialCocharacter_iff_maxUnramifiedCompletion_newtonHom_eq`.
* `TauCeti.IsDecentPoint.leviDefiningHopfIdeal_eq_centralizerHopfIdeal_newtonHom`: `l` and `ν_b`
  have the same centralizer in `G_L`. Over the completed maximal unramified extension this is
  `leviDefiningHopfIdeal_eq_centralizerHopfIdeal_maxUnramifiedCompletion_newtonHom`, in the same
  namespace.
* `TauCeti.IsDecentPoint.mapValue_lid_cocharacterCentralizerHom`: the element `(r ν_b)(π)` of
  `J_b(E)` is the norm of `b`. Over the completed maximal unramified extension this is
  `TauCeti.IsDecentPoint.mapValue_lid_maxUnramifiedCompletion_cocharacterCentralizerHom`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), Definition 1.8.
-/

public section

open TensorProduct ValuativeRel WithConv TauCeti.SlopeProtorus

namespace TauCeti.IsDecentPoint

variable {E L H : Type*} [Field E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {π : Lˣ} {r : ℕ}

section Bialgebra

variable [Semiring H] [Bialgebra E H] {b : WithConv (H →ₐ[E] L)}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- **The cocharacter of a decent point is `r ν_b`.** Let `b` be decent of period `r` with
cocharacter `l`. Then `r ν_b` is the composite of the character `D → 𝔾ₘ` of slope `1` with `l`. -/
theorem character_one_comp_eq (hb : IsDecentPoint σ π b r l) (hσπ : (σ : L →ₐ[E] L) π = π)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L))) :
    (character L 1).comp l = (scale L r).comp (newtonHom π.ne_zero hσπ h) := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := H) L
  have : Module.Free L (L ⊗[E] H) :=
    let := Module.addCommMonoidToAddCommGroup L (M := L ⊗[E] H)
    inferInstance
  obtain ⟨f, a, hf⟩ := hb.exists_basis_iterate_eq (V := H) (Module.Free.chooseBasis L (L ⊗[E] H))
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb.pos.ne'
  -- Compare the values at the elements `f i` of a basis, which have weight `a i` for `l`.
  have key (i) : (character L 1).comp l (f i) =
      (scale L r).comp (newtonHom π.ne_zero hσπ h) (f i) := by
    obtain ⟨hl, hΦ, -⟩ := hf i
    rw [← weightSpace_character_comp _ l one_ne_zero, Comodule.baseChange_self] at hl
    have hl' := DiagonalizableGroup.map_eq_counit_smul_single_of_mem_weightSpace _ hl
    rw [BialgHom.toCoalgHom_apply] at hl'
    have hslope : f i ∈ (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L)
        (a i / r) := by
      refine LinearMap.mem_slopeSpace_of_iterate_eq hb.pos (mul_div_cancel₀ _ hr).symm ?_
      rw [← hΦ, Comodule.coe_semilinearEndOfPoint]
      simp only [LinearMap.coe_comp, Function.comp_def, ScalarAut.semilinearMap_apply]
    rw [hl', BialgHom.comp_apply, newtonHom_apply_of_mem _ _ _ hslope, scale_single]
    simp [div_mul_cancel₀ _ hr]
  have hlin := f.ext (f₁ := ((character L 1).comp l).toLinearMap)
    (f₂ := ((scale L r).comp (newtonHom π.ne_zero hσπ h)).toLinearMap) key
  exact BialgHom.ext (LinearMap.congr_fun hlin)

/-- **The cocharacter of a decent point is trivial exactly when its Newton morphism is.** -/
theorem eq_trivialCocharacter_iff_newtonHom_eq (hb : IsDecentPoint σ π b r l)
    (hσπ : (σ : L →ₐ[E] L) π = π)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L))) :
    l = trivialCocharacter L (L ⊗[E] H) ↔
      newtonHom π.ne_zero hσπ h =
        (Bialgebra.unitBialgHom L (CoordinateRing L)).comp
          (Bialgebra.counitBialgHom L (L ⊗[E] H)) :=
  eq_trivialCocharacter_iff_of_character_comp_eq one_ne_zero (Nat.cast_ne_zero.2 hb.pos.ne')
    (hb.character_one_comp_eq hσπ h)

end Bialgebra

/-- **The cocharacter of a decent point and its Newton morphism have the same centralizer.** Let `b`
be decent with cocharacter `l`. The dynamic Levi subgroup of `l` in `G_L` is the centralizer of
`ν_b`. -/
theorem leviDefiningHopfIdeal_eq_centralizerHopfIdeal_newtonHom [CommRing H] [HopfAlgebra E H]
    {b : WithConv (H →ₐ[E] L)} {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
    (hb : IsDecentPoint σ π b r l) (hσπ : (σ : L →ₐ[E] L) π = π)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L))) :
    Cocharacter.leviDefiningHopfIdeal l =
      BialgHom.centralizerHopfIdeal (newtonHom π.ne_zero hσπ h) :=
  leviDefiningHopfIdeal_eq_centralizerHopfIdeal_of_character_one_comp_eq
    (Nat.cast_ne_zero.2 hb.pos.ne') (hb.character_one_comp_eq hσπ h)

section HopfAlgebra

variable [CommSemiring H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] L)}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- **The central element `(r ν_b)(π)` of `J_b(E)` is the norm of `b`**, for a decent point `b` of
period `r` and an element `π₀` of `E` with image `π`: under `G(E ⊗[E] L) ≃ G(L)` it is
`b σ(b) ⋯ σ^(r-1)(b)`. It is central by
`TauCeti.SlopeProtorus.cocharacterCentralizerHom_mem_center`. -/
theorem mapValue_lid_cocharacterCentralizerHom (hb : IsDecentPoint σ π b r l)
    (hσπ : (σ : L →ₐ[E] L) π = π)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L)))
    {π₀ : Eˣ} (hπ₀ : algebraMap E L π₀ = π) :
    AlgHom.mapValue (Algebra.TensorProduct.lid E L : E ⊗[E] L →ₐ[E] L)
        (cocharacterCentralizerHom E π.ne_zero hσπ h
          (hb.character_one_comp_eq hσπ h) π₀ : WithConv (H →ₐ[E] E ⊗[E] L)) =
      (AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b := by
  have hu : Units.map ((Algebra.TensorProduct.lid E L : E ⊗[E] L →ₐ[E] L).comp
      Algebra.TensorProduct.includeLeft).toMonoidHom π₀ = π :=
    Units.ext (by simp [← hπ₀, Algebra.algebraMap_eq_smul_one])
  rw [mapValue_cocharacterCentralizerHom _ _ _ _ _ (by ext; simp), MulEquiv.symm_apply_eq,
    hb.twistedNorm_eq, hu]

end HopfAlgebra

section MaxUnramifiedCompletion

open MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [Semiring H] [HopfAlgebra E H]

/-- **The cocharacter of a decent point over `Breve E` is `r ν_b`**, for the Newton morphism `ν_b`
of `TauCeti.MaxUnramifiedCompletion.newtonHom`. Let `b ∈ G(Breve E)` be decent of period `r` with
cocharacter `l`, for the Frobenius and a uniformizer `π` of `E`. Then `r ν_b` is the composite
of the character `D → 𝔾ₘ` of slope `1` with `l`. -/
theorem character_one_comp_eq_maxUnramifiedCompletion_newtonHom {π : 𝒪[E]} (hπ : Irreducible π)
    {ϖ : (Breve E)ˣ} (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    {b : WithConv (H →ₐ[E] Breve E)} {r : ℕ}
    {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hb : IsDecentPoint (frobenius E) ϖ b r l) :
    (character (Breve E) 1).comp l =
      (scale (Breve E) r).comp (MaxUnramifiedCompletion.newtonHom b) := by
  have hσ : ((frobenius E : Breve E →ₐ[E] Breve E)) (ϖ : Breve E) = ϖ := by
    rw [hϖ]
    exact AlgHomClass.commutes _ _
  have h := isInternal_slopeSpace_semilinearEndOfPoint hπ H b
  rw [← hϖ] at h
  refine (hb.character_one_comp_eq hσ h).trans
    (congrArg (scale (Breve E) r).comp (eq_newtonHom b hπ fun q ↦ ?_))
  rw [← hϖ]
  exact slopeSpace_le_weightSpace_newtonHom H ϖ.ne_zero hσ h q

/-- **The cocharacter of a decent point over `Breve E` is trivial exactly when its Newton morphism
is.** Here `b ∈ G(Breve E)` is decent with cocharacter `l`, for the Frobenius and a uniformizer `π`
of `E`. -/
theorem eq_trivialCocharacter_iff_maxUnramifiedCompletion_newtonHom_eq {π : 𝒪[E]}
    (hπ : Irreducible π) {ϖ : (Breve E)ˣ} (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    {b : WithConv (H →ₐ[E] Breve E)} {r : ℕ}
    {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hb : IsDecentPoint (frobenius E) ϖ b r l) :
    l = trivialCocharacter (Breve E) (Breve E ⊗[E] H) ↔
      MaxUnramifiedCompletion.newtonHom b =
        (Bialgebra.unitBialgHom (Breve E) (CoordinateRing (Breve E))).comp
          (Bialgebra.counitBialgHom (Breve E) (Breve E ⊗[E] H)) :=
  -- The explicit arguments keep Lean from comparing ring structures on `Breve E`.
  eq_trivialCocharacter_iff_of_character_comp_eq (R := Breve E) (H := Breve E ⊗[E] H) (l := l)
    (ν := MaxUnramifiedCompletion.newtonHom b) one_ne_zero (Nat.cast_ne_zero.2 hb.pos.ne')
    (hb.character_one_comp_eq_maxUnramifiedCompletion_newtonHom hπ hϖ)

/-- **The cocharacter of a decent point over `Breve E` and its Newton morphism have the same
centralizer.** Let `b ∈ G(Breve E)` be decent with cocharacter `l`, for the Frobenius and a
uniformizer `π` of `E`. The dynamic Levi subgroup of `l` is the centralizer of `ν_b`. -/
theorem leviDefiningHopfIdeal_eq_centralizerHopfIdeal_maxUnramifiedCompletion_newtonHom
    {H : Type*} [CommRing H] [HopfAlgebra E H] {π : 𝒪[E]} (hπ : Irreducible π)
    {ϖ : (Breve E)ˣ} (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    {b : WithConv (H →ₐ[E] Breve E)} {r : ℕ}
    {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hb : IsDecentPoint (frobenius E) ϖ b r l) :
    Cocharacter.leviDefiningHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H) l =
      BialgHom.centralizerHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H)
        (MaxUnramifiedCompletion.newtonHom b) :=
  leviDefiningHopfIdeal_eq_centralizerHopfIdeal_of_character_one_comp_eq
    (Nat.cast_ne_zero.2 hb.pos.ne')
    (hb.character_one_comp_eq_maxUnramifiedCompletion_newtonHom hπ hϖ)

/-- **The central element `(r ν_b)(π)` of `J_b(E)` is the norm of `b`**, for a decent point
`b ∈ G(Breve E)` of period `r` for the Frobenius and a uniformizer `π` of `E`: under
`G(E ⊗[E] Breve E) ≃ G(Breve E)` it is `b σ(b) ⋯ σ^(r-1)(b)`. It is central by
`TauCeti.MaxUnramifiedCompletion.cocharacterCentralizerHom_mem_center`. -/
theorem mapValue_lid_maxUnramifiedCompletion_cocharacterCentralizerHom {H : Type*} [CommSemiring H]
    [HopfAlgebra E H] {π : 𝒪[E]} (hπ : Irreducible π) {π₀ : Eˣ} (hπ₀ : (π₀ : E) = π)
    {ϖ : (Breve E)ˣ} (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    {b : WithConv (H →ₐ[E] Breve E)} {r : ℕ}
    {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hb : IsDecentPoint (frobenius E) ϖ b r l) :
    AlgHom.mapValue (Algebra.TensorProduct.lid E (Breve E) : E ⊗[E] Breve E →ₐ[E] Breve E)
        (MaxUnramifiedCompletion.cocharacterCentralizerHom E
          (hb.character_one_comp_eq_maxUnramifiedCompletion_newtonHom hπ hϖ) π₀ :
            WithConv (H →ₐ[E] E ⊗[E] Breve E)) =
      (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r b := by
  have hσ : ((frobenius E : Breve E →ₐ[E] Breve E)) (ϖ : Breve E) = ϖ := by
    rw [hϖ]
    exact AlgHomClass.commutes _ _
  have h := isInternal_slopeSpace_semilinearEndOfPoint hπ H b
  rw [← hϖ] at h
  -- The point given by `l` does not depend on the uniformizer in the construction.
  rw [MaxUnramifiedCompletion.coe_cocharacterCentralizerHom_apply,
    ← hb.mapValue_lid_cocharacterCentralizerHom hσ h (hπ₀ ▸ hϖ.symm),
    SlopeProtorus.coe_cocharacterCentralizerHom_apply]

end MaxUnramifiedCompletion

end TauCeti.IsDecentPoint
