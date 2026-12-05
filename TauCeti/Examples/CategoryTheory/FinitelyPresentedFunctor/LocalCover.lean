/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.End
import TauCeti.Algebra.Category.FGModuleCat.Residue.Basic
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.AlmostSplit

/-!
# Tests: the projective cover of the simple functor at a local ring

Let `R` be a commutative local ring, such as `k[ε]/(ε²)`, and `B = R` in `mod R`. The
projection `(-, B) ⟶ S_B = (-, B) / rad(-, B)` is a projective cover. Evaluated at `B` it is
`R ⟶ R / 𝔪`: it kills an endomorphism `h` of `B` exactly when `h 1` lies in the maximal ideal `𝔪`,
which is `εR` for `k[ε]/(ε²)`. Evaluated at the residue field `k = R / 𝔪` it is `Hom(k, B) ⟶ 0`
when `R` is not a field: no map `k ⟶ B` is an isomorphism.
-/

namespace TauCeti

open CategoryTheory _root_.IsLocalRing Opposite

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **`(-, B) ⟶ S_B` is a projective cover.** -/
example : IsRepresentableProjectiveCover (simpleFunctorπ (FGModuleCat.of R R)) :=
  isRepresentableProjectiveCover_preadditiveYonedaMap_jacobsonRadicalIdeal _

/-- **At `B`, the cover is `R ⟶ R / 𝔪`**: it kills `h : B ⟶ B` exactly when `h 1 ∈ 𝔪`. -/
example (h : FGModuleCat.of R R ⟶ FGModuleCat.of R R) :
    (simpleFunctorπ (FGModuleCat.of R R)).app (op (FGModuleCat.of R R)) h = 0 ↔
      h.hom.hom 1 ∈ maximalIdeal R := by
  -- `End B ≃ Rᵐᵒᵖ` sends `h` to `h 1`, so `End B` is local.
  let φ := (FGModuleCat.endRingEquiv (FGModuleCat.of R R)).trans (RingEquiv.moduleEndSelf R).symm
  have : Nontrivial (End (FGModuleCat.of R R)) := φ.toEquiv.nontrivial
  have : IsLocalRing (End (FGModuleCat.of R R)) :=
    .of_surjective' φ.symm.toRingHom φ.symm.surjective
  rw [simpleFunctorπ_app_eq_zero_iff, show h = (End.of h).asHom from rfl,
    mem_jacobsonRadical_self_iff_not_isUnit, mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
  have hφ : φ (End.of h) = MulOpposite.op (h.hom.hom 1) := by
    simp only [φ, RingEquiv.trans_apply, RingEquiv.moduleEndSelf_symm_apply]
    rw [FGModuleCat.endRingEquiv_apply]
  exact (MulEquiv.isUnit_map φ).symm.trans (by rw [hφ, isUnit_op])

/-- **At the residue field, the cover is zero** when `R` is not a field: every `h : k ⟶ B` is
killed, since `𝔪` kills `k` but not `B`. -/
example (hR : maximalIdeal R ≠ ⊥) (h : residueFG R ⟶ FGModuleCat.of R R) :
    (simpleFunctorπ (FGModuleCat.of R R)).app (op (residueFG R)) h = 0 := by
  -- `End B ≃ Rᵐᵒᵖ` sends `h` to `h 1`, so `End B` is local.
  let φ := (FGModuleCat.endRingEquiv (FGModuleCat.of R R)).trans (RingEquiv.moduleEndSelf R).symm
  have : Nontrivial (End (FGModuleCat.of R R)) := φ.toEquiv.nontrivial
  have : IsLocalRing (End (FGModuleCat.of R R)) :=
    .of_surjective' φ.symm.toRingHom φ.symm.surjective
  rw [simpleFunctorπ_app_eq_zero_iff, mem_jacobsonRadical_iff_not_isIso]
  intro _
  -- If `h` were invertible, `1 = h s` for some `s`, and a nonzero `ε ∈ 𝔪` would give
  -- `ε = h (ε • s) = h 0 = 0`.
  obtain ⟨ε, hε, hε₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
  set s := (inv h).hom.hom 1
  have hs : h.hom.hom s = 1 := by simp [s]
  have hεs : ε • s = 0 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective s
    rw [← hr, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]
    exact Ideal.mul_mem_right r _ hε
  apply hε₀
  simpa [hs] using congr(h.hom.hom $hεs)

end TauCeti
