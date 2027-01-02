/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OreLocalization.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# Multiplicative maps of Ore localizations

The universal lift of an injective monoid homomorphism remains injective. It is surjective if and
only if every element of the target has a left multiple by the image of a denominator in the image
of the homomorphism (`universalMulHom_surjective_iff`). An inclusion of denominator submonoids
induces a monoid homomorphism between their Ore localizations. `mapOfLE_self` identifies the map for
equality with the identity. By `mapOfLE_comp_mapOfLE`, enlarging the denominator submonoid twice
gives the map for the composite inclusion.
-/

public section

namespace OreLocalization

variable {M N : Type*} [Monoid M] [Monoid N] {S T : Submonoid M} [OreSet S] [OreSet T]

/-- The unit associated to a denominator has the same value as its numerator image. -/
@[simp]
theorem coe_numeratorUnit (s : S) :
    (numeratorUnit s : OreLocalization S M) = numeratorHom (s : M) :=
  (rfl)

/-- The inverse of the unit associated to a denominator is the fraction with numerator one. -/
@[simp]
theorem coe_inv_numeratorUnit (s : S) :
    (↑(numeratorUnit s)⁻¹ : OreLocalization S M) = 1 /ₒ s :=
  (rfl)

/-- The universal multiplicative lift of an injective monoid homomorphism is injective. -/
theorem universalMulHom_injective
    (f : M →* N) (fS : S →* Nˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalMulHom f fS hf) := by
  intro x y hxy
  induction x using OreLocalization.ind with | _ r s
  induction y using OreLocalization.ind with | _ r' s'
  obtain ⟨v, u, h⟩ := oreCondition (s' : M) s
  let F := universalMulHom f fS hf
  have heq := congrArg (fun z ↦ F ((v * s) /ₒ (1 : S)) * z) hxy
  rw [← map_mul F, ← map_mul F, OreLocalization.mul_cancel', ← h,
    OreLocalization.mul_cancel'] at heq
  have hnum := hinj (by
    simpa only [← numeratorHom_apply, F, universalMulHom_commutes] using heq)
  exact oreDiv_eq_iff.mpr ⟨u, v, hnum.symm, h⟩

/-- The universal multiplicative lift of `f` is surjective if and only if every element of the
target has a left multiple by some `f s`, with `s` a denominator, in the range of `f`. -/
theorem universalMulHom_surjective_iff (f : M →* N) (fS : S →* Nˣ) (hf : ∀ s : S, f s = fS s) :
    Function.Surjective (universalMulHom f fS hf) ↔ ∀ t, ∃ s : S, f s * t ∈ Set.range f := by
  refine forall_congr' fun t ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    induction x using OreLocalization.ind with | _ r s
    exact ⟨s, r, by rw [universalMulHom_apply, hf, Units.mul_inv_cancel_left]⟩
  · rintro ⟨s, r, hr⟩
    exact ⟨r /ₒ s, by rw [universalMulHom_apply, hr, hf, Units.inv_mul_cancel_left]⟩

/-- The numerator units as a monoid homomorphism from the denominator submonoid. -/
def numeratorUnitHom (S : Submonoid M) [OreSet S] : S →* (OreLocalization S M)ˣ :=
  Units.liftRight (numeratorHom.comp S.subtype) numeratorUnit coe_numeratorUnit

@[simp]
theorem numeratorUnitHom_apply (s : S) : numeratorUnitHom S s = numeratorUnit s :=
  Units.ext (Units.coe_liftRight coe_numeratorUnit s)

/-- The canonical monoid map between Ore localizations induced by an inclusion of Ore sets. -/
def mapOfLE (hST : S ≤ T) : OreLocalization S M →* OreLocalization T M :=
  universalMulHom numeratorHom ((numeratorUnitHom T).comp (Submonoid.inclusion hST))
    (fun s ↦ by simp)

/-- The inclusion map retains the numerator and maps the denominator by the submonoid inclusion. -/
@[simp]
theorem mapOfLE_apply (hST : S ≤ T) (r : M) (s : S) :
    mapOfLE hST (r /ₒ s) = r /ₒ Submonoid.inclusion hST s := by
  rw [mapOfLE, universalMulHom_apply]
  simp only [MonoidHom.comp_apply, numeratorUnitHom_apply, coe_inv_numeratorUnit,
    numeratorHom_apply, mul_div_one, one_mul]

@[simp]
theorem mapOfLE_self (S : Submonoid M) [OreSet S] :
    mapOfLE (le_refl S) = MonoidHom.id (OreLocalization S M) := by
  ext x
  induction x using OreLocalization.ind with | _ r s
  rw [mapOfLE_apply, MonoidHom.id_apply]
  have hs : Submonoid.inclusion (le_refl S) s = s :=
    Subtype.ext (Submonoid.coe_inclusion _ _)
  rw [hs]

@[simp]
theorem mapOfLE_comp_mapOfLE {U : Submonoid M} [OreSet U] (hST : S ≤ T) (hTU : T ≤ U) :
    (mapOfLE hTU).comp (mapOfLE hST) = mapOfLE (hST.trans hTU) := by
  ext x
  induction x using OreLocalization.ind with | _ r s
  simp only [MonoidHom.comp_apply, mapOfLE_apply]
  have hs : Submonoid.inclusion hTU (Submonoid.inclusion hST s) =
      Submonoid.inclusion (hST.trans hTU) s := Subtype.ext (by
    simp only [Submonoid.coe_inclusion])
  rw [hs]

@[simp]
theorem mapOfLE_mapOfLE {U : Submonoid M} [OreSet U] (hST : S ≤ T) (hTU : T ≤ U)
    (x : OreLocalization S M) :
    mapOfLE hTU (mapOfLE hST x) = mapOfLE (hST.trans hTU) x :=
  DFunLike.congr_fun (mapOfLE_comp_mapOfLE hST hTU) x

@[simp]
theorem mapOfLE_comp_numeratorHom (hST : S ≤ T) :
    (mapOfLE hST).comp numeratorHom = numeratorHom := by
  ext r
  simp only [MonoidHom.comp_apply, mapOfLE, universalMulHom_commutes]

@[simp↓]
theorem mapOfLE_numeratorHom (hST : S ≤ T) (r : M) :
    mapOfLE hST (numeratorHom r) = numeratorHom r :=
  DFunLike.congr_fun (mapOfLE_comp_numeratorHom hST) r

/-- Restricting a universal lift along an inclusion restricts its denominator map. -/
theorem universalMulHom_comp_mapOfLE (hST : S ≤ T) (f : M →* N) (fT : T →* Nˣ)
    (hfT : ∀ t : T, f t = fT t) :
    (universalMulHom f fT hfT).comp (mapOfLE hST) =
      universalMulHom f (fT.comp (Submonoid.inclusion hST))
        (fun s ↦ hfT ⟨s.val, hST s.property⟩) := by
  apply universalMulHom_unique
  intro r
  rw [← MonoidHom.comp_apply, MonoidHom.comp_assoc, mapOfLE_comp_numeratorHom]
  exact universalMulHom_commutes f fT hfT

end OreLocalization
