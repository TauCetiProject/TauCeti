/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashModification.UniversalProperty

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Isomorphic sheaves have isomorphic Nash modifications

Let `F ≅ F'` be isomorphic quasi-coherent sheaves on a scheme `X`, finite locally free of constant
rank `r` over opens `U ≤ U'` respectively, with `U` scheme-theoretically dense in `U'`. Then the
Nash modifications `N(X, F, r, U)` and `N(X, F', r, U')` are isomorphic over `X`, compatibly with
their universal quotients. For `F = F'` this is the independence of the Nash modification of the
open, which `AlgebraicGeometry.Scheme.Modules.ker_nashModificationSection_of_le` states as an
equality of closed subschemes of the Grassmannian.

Density is needed: for `U` empty and `U'` nonempty, the first Nash modification is empty and the
second is not.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isSchemeTheoreticallyDominant_preimage_nashModificationToBase`:
  the part of `N(X, F, r, U)` over an open containing `U` is scheme-theoretically dense.
* `AlgebraicGeometry.Scheme.Modules.nashModificationCongr`: the isomorphism of Nash modifications.
* `AlgebraicGeometry.Scheme.Modules.nashModificationCongrQuotientIso`: its compatibility with the
  universal quotients.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)

/-- The part of the Nash modification `N(X, F, r, U)` over any open containing `U` is
scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_preimage_nashModificationToBase {V : X.Opens} (hUV : U ≤ V) :
    IsSchemeTheoreticallyDominant (nashModificationToBase F r U hF hr ⁻¹ᵁ V).ι := by
  refine Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset
    (toNashModification F r U hF hr) ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
    toNashModification_nashModificationToBase]
  exact hUV x.property

/-- If `W` is scheme-theoretically dense in `U`, the part of the Nash modification `N(X, F, r, U)`
over `W` is scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_preimage_nashModificationToBase_of_le {W : X.Opens}
    (hWU : W ≤ U) [IsSchemeTheoreticallyDominant (X.homOfLE hWU)] :
    IsSchemeTheoreticallyDominant (nashModificationToBase F r U hF hr ⁻¹ᵁ W).ι := by
  refine Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset
    (X.homOfLE hWU ≫ toNashModification F r U hF hr) ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc,
    toNashModification_nashModificationToBase, X.homOfLE_ι]
  exact x.property

variable {F} {F' : X.Modules} [F'.IsQuasicoherent] (e : F ≅ F') {U} {U' : X.Opens} (hle : U ≤ U')
  [IsSchemeTheoreticallyDominant (X.homOfLE hle)]
  (hF' : Scheme.Modules.isFiniteLocallyFree U' ((Scheme.Modules.pullback U'.ι).obj F'))
  (hr' : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U'.ι).obj F', hF'⟩ x = r)

/-- **Isomorphic sheaves have isomorphic Nash modifications.** For an isomorphism `F ≅ F'` and an
open `U` scheme-theoretically dense in `U'`, the isomorphism `N(X, F, r, U) ≅ N(X, F', r, U')`. It
lies over `X`, and is the only morphism that does. -/
def nashModificationCongr :
    nashModification F r U hF hr ≅ nashModification F' r U' hF' hr' :=
  have h₁ := isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr le_rfl
  have h₁' := isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr hle
  have h₂ := isSchemeTheoreticallyDominant_preimage_nashModificationToBase F' r U' hF' hr' le_rfl
  have h₂' := isSchemeTheoreticallyDominant_preimage_nashModificationToBase_of_le F' r U' hF' hr'
    hle
  { hom := nashModificationLift F' r U' hF' hr' (nashModificationToBase F r U hF hr)
      ((pullback _).map e.inv ≫ nashModificationQuotientπ F r U hF hr)
      (rank_nashModificationQuotient F r U hF hr)
    inv := nashModificationLift F r U hF hr (nashModificationToBase F' r U' hF' hr')
      ((pullback _).map e.hom ≫ nashModificationQuotientπ F' r U' hF' hr')
      (rank_nashModificationQuotient F' r U' hF' hr')
    hom_inv_id := nashModification_hom_ext F r U hF hr (nashModificationToBase F r U hF hr)
      (by simp) (by simp)
    inv_hom_id := nashModification_hom_ext F' r U' hF' hr' (nashModificationToBase F' r U' hF' hr')
      (by simp) (by simp) }

/-- The isomorphism of Nash modifications lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationCongr_hom_toBase :
    (nashModificationCongr r hF hr e hle hF' hr').hom ≫ nashModificationToBase F' r U' hF' hr' =
      nashModificationToBase F r U hF hr :=
  have := isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr hle
  nashModificationLift_toBase F' r U' hF' hr' _ _ _

/-- The inverse of the isomorphism of Nash modifications lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationCongr_inv_toBase :
    (nashModificationCongr r hF hr e hle hF' hr').inv ≫ nashModificationToBase F r U hF hr =
      nashModificationToBase F' r U' hF' hr' := by
  rw [Iso.inv_comp_eq, nashModificationCongr_hom_toBase]

/-- The isomorphism of Nash modifications identifies their universal quotients
(`AlgebraicGeometry.Scheme.Modules.nashModificationQuotientπ_nashModificationCongrQuotientIso_hom`).
-/
def nashModificationCongrQuotientIso :
    (nashModificationQuotient F r U hF hr).obj ≅
      (pullback (nashModificationCongr r hF hr e hle hF' hr').hom).obj
        (nashModificationQuotient F' r U' hF' hr').obj :=
  have := isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr hle
  nashModificationQuotientPullbackIso F' r U' hF' hr' (nashModificationToBase F r U hF hr)
    ((pullback _).map e.inv ≫ nashModificationQuotientπ F r U hF hr)
    (rank_nashModificationQuotient F r U hF hr) _
    (nashModificationCongr_hom_toBase r hF hr e hle hF' hr')

/-- The identification of the universal quotients is compatible with the projections and the given
isomorphism `F ≅ F'`. -/
@[reassoc (attr := simp)]
theorem nashModificationQuotientπ_nashModificationCongrQuotientIso_hom :
    nashModificationQuotientπ F r U hF hr ≫
        (nashModificationCongrQuotientIso r hF hr e hle hF' hr').hom =
      (pullback (nashModificationToBase F r U hF hr)).map e.hom ≫
        (pullbackCongr (nashModificationCongr_hom_toBase r hF hr e hle hF' hr').symm).hom.app F' ≫
        (pullbackComp _ (nashModificationToBase F' r U' hF' hr')).inv.app F' ≫
        (pullback (nashModificationCongr r hF hr e hle hF' hr').hom).map
          (nashModificationQuotientπ F' r U' hF' hr') := by
  have := isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr hle
  rw [nashModificationCongrQuotientIso,
    ← comp_nashModificationQuotientPullbackIso_hom F' r U' hF' hr'
    (nashModificationToBase F r U hF hr)
    ((pullback _).map e.inv ≫ nashModificationQuotientπ F r U hF hr)
    (rank_nashModificationQuotient F r U hF hr) _
    (nashModificationCongr_hom_toBase r hF hr e hle hF' hr'), Category.assoc,
    ← Functor.map_comp_assoc, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end

end AlgebraicGeometry.Scheme.Modules
