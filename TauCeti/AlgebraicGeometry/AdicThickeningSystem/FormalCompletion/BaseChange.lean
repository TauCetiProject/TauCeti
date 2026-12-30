/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Pullback
public import TauCeti.AlgebraicGeometry.Fibers

/-!
# Base change of formal completions

Let `I` be an ideal sheaf on a base scheme `S`. In a fibre product `P = X ×_S T`, complete
each scheme along the inverse image of `I`. The resulting square is cartesian at each
infinitesimal level and is a pullback of adic thickening systems. The projections are the
restrictions of the original projections. In particular this applies to completed extension
of scalars for p-adic formal models, where the first level is formed over the quotient by
`p` and can be further pulled back to the residue field.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry (AdicThickeningSystem)

universe u

namespace AlgebraicGeometry.Scheme.formalCompletion

open IdealSheafData

variable {P X T S : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- In a scheme fibre square over `S`, completing all four schemes along the inverse image of
an ideal sheaf on `S` gives a cartesian square at every infinitesimal level. -/
theorem isPullback_map_app_of_isPullback (sq : IsPullback a b f g) (I : S.IdealSheafData) (n : ℕ) :
    IsPullback
      ((map (I := (I.comap g).comap b) (J := I.comap f) a
        (by rw [← comap_comp, sq.w, comap_comp])).app n)
      ((map (J := I.comap g) b le_rfl).app n)
      ((map (J := I) f le_rfl).app n)
      ((map (J := I) g le_rfl).app n) := by
  have ha : (I.comap f).comap a = (I.comap g).comap b := by
    rw [← comap_comp, sq.w, comap_comp]
  -- Pull back over the uncompleted base first, then cancel the base square for `X`.
  have outer := ((isPullback_map_app (J := I.comap g) b rfl n).flip.paste_vert sq.flip).flip
  rw [← map_app_toScheme a ha.le n, ← map_app_toScheme g le_rfl n] at outer
  refine outer.of_right ?_ (isPullback_map_app f rfl n)
  have comm := (map_comp_eq (K := I) sq.w ha.le le_rfl (comap_comp I b g).le).trans
    (map_comp b g le_rfl le_rfl).symm
  exact congrArg (fun m ↦ AdicThickeningSystem.Hom.app m n) comm

/-- In a scheme fibre square over `S`, completing all four schemes along the inverse image of
an ideal sheaf on `S` gives a pullback square of adic thickening systems, with the canonical
restriction maps as its projections. -/
theorem isPullback_map_of_isPullback (sq : IsPullback a b f g) (I : S.IdealSheafData) :
    IsPullback
      (map (I := (I.comap g).comap b) (J := I.comap f) a
        (by rw [← comap_comp, sq.w, comap_comp]))
      (map (J := I.comap g) b le_rfl)
      (map (J := I) f le_rfl)
      (map (J := I) g le_rfl) := by
  let := isAdicHom_map (J := I) g rfl
  have h := isPullback_map_app_of_isPullback sq I
  have comm : CommSq
      (map (I := (I.comap g).comap b) (J := I.comap f) a
        (by rw [← comap_comp, sq.w, comap_comp]))
      (map (J := I.comap g) b le_rfl)
      (map (J := I) f le_rfl) (map (J := I) g le_rfl) :=
    ⟨AdicThickeningSystem.hom_ext (fun n ↦ (h n).w)⟩
  let lift := AdicThickeningSystem.pullback.lift _ _ comm.w
  have : IsIso lift := (AdicThickeningSystem.isIso_iff_forall_isIso_app lift).2 fun n ↦ by
    rw [AdicThickeningSystem.pullback.lift_app]
    exact (h n).isoPullback.isIso_hom
  let pb := AdicThickeningSystem.isPullback_pullback
    (map (J := I) f le_rfl) (map (J := I) g le_rfl)
  exact pb.of_iso' (asIso lift) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [lift]) (by simp [lift]) (by simp) (by simp)

end AlgebraicGeometry.Scheme.formalCompletion

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

open _root_.AlgebraicGeometry IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {J : Ideal R} (hJ : J ≤ maximalIdeal R)

/-- The closed point of a local ring factors through every infinitesimal neighbourhood of
an ideal contained in its maximal ideal. -/
noncomputable def specResidueToInfinitesimalBase (n : ℕ) :
    Spec (.of (ResidueField R)) ⟶ (spf J).X n :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.lift (J ^ (n + 1)) (algebraMap R (ResidueField R)) fun x hx ↦ by
      apply RingHom.mem_ker.mp
      rw [ResidueField.algebraMap_eq, ker_residue]
      exact hJ (Ideal.pow_le_self (Nat.succ_ne_zero n) hx)))

instance isClosedImmersion_specResidueToInfinitesimalBase (n : ℕ) :
    IsClosedImmersion (specResidueToInfinitesimalBase hJ n) := by
  rw [specResidueToInfinitesimalBase]
  apply IsClosedImmersion.spec_of_surjective
  intro y
  obtain ⟨x, hx⟩ := residue_surjective y
  exact ⟨Ideal.Quotient.mk _ x, hx⟩

/-- The map from the closed point through an infinitesimal neighbourhood is the original
closed-point map upon composition with the inclusion into the base spectrum. -/
@[simp]
theorem specResidueToInfinitesimalBase_specMap_quotient_mk (n : ℕ) :
    specResidueToInfinitesimalBase hJ n ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) := by
  rw [specResidueToInfinitesimalBase]
  -- `Spec.map_comp` needs the affine quotient presentation of `(spf J).X n`.
  erw [← Spec.map_comp]
  congr 1

end TauCeti.AlgebraicGeometry.AdicThickeningSystem

namespace AlgebraicGeometry.Scheme.Hom

open IsLocalRing TauCeti TauCeti.AlgebraicGeometry.AdicThickeningSystem
open IdealSheafData formalCompletion

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
variable (f : X ⟶ Spec (.of R)) {J : Ideal R} (hJ : J ≤ maximalIdeal R)

local notation "K" => comap (ofIdealSpec (R := CommRingCat.of R) J) f
local notation "𝔛" => X.formalCompletion K
local notation "ι" => specialFiberι R f

/-- The morphism from the residue-field fibre to the `n`-th infinitesimal fibre of the completion
along `J`. For `J = (p)` and `n = 0` it is the closed immersion obtained by base change along
the residue quotient `R/p → κ(R)`. -/
noncomputable def residueFiberToInfinitesimalFiber (n : ℕ) :
    (specialFiber R f).left ⟶ (𝔛).X n :=
  (f.isPullback_infinitesimalFiberToSpec J n).lift ι
    ((specialFiber R f).hom ≫ specResidueToInfinitesimalBase hJ n)
    (by
      have h : specResidueToInfinitesimalBase hJ n ≫ (spfToSpec J).app n =
          Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) := by
        rw [spfToSpec_app]
        exact specResidueToInfinitesimalBase_specMap_quotient_mk hJ n
      exact (specialFiberι_toBase R f).trans
        ((congrArg ((specialFiber R f).hom ≫ ·) h.symm).trans (Category.assoc _ _ _).symm))

/-- The morphism from the residue-field fibre to an infinitesimal fibre preserves the
projection to the original scheme. -/
@[reassoc (attr := simp)]
theorem residueFiberToInfinitesimalFiber_toScheme (n : ℕ) :
    f.residueFiberToInfinitesimalFiber hJ n ≫ toScheme X K n = ι :=
  (f.isPullback_infinitesimalFiberToSpec J n).lift_fst _ _ _

/-- The residue-field fibre is the pullback of any infinitesimal fibre along the closed point
of its base. In particular the reduction from the fibre modulo `p` to the residue-field fibre
uses the quotient map `R/p → κ(R)`. -/
theorem isPullback_residueFiberToInfinitesimalFiber (n : ℕ) :
    IsPullback (f.residueFiberToInfinitesimalFiber hJ n) (specialFiber R f).hom
      ((f.infinitesimalFiberToSpec J).app n) (specResidueToInfinitesimalBase hJ n) := by
  have outer := isPullback_specialFiber R f
  rw [← specResidueToInfinitesimalBase_specMap_quotient_mk hJ n, ← spfToSpec_app] at outer
  exact outer.of_right' (f.isPullback_infinitesimalFiberToSpec J n)

instance isClosedImmersion_residueFiberToInfinitesimalFiber (n : ℕ) :
    IsClosedImmersion (f.residueFiberToInfinitesimalFiber hJ n) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (f.isPullback_residueFiberToInfinitesimalFiber hJ n).flip inferInstance

/-- The morphism from the residue-field fibre respects the projection to the infinitesimal
neighbourhood of the base. -/
@[reassoc (attr := simp)]
theorem residueFiberToInfinitesimalFiber_infinitesimalFiberToSpec (n : ℕ) :
    f.residueFiberToInfinitesimalFiber hJ n ≫ (f.infinitesimalFiberToSpec J).app n =
      (specialFiber R f).hom ≫ specResidueToInfinitesimalBase hJ n :=
  (f.isPullback_residueFiberToInfinitesimalFiber hJ n).w

/-- The maps from the residue-field fibre agree under the transition to the next infinitesimal
neighbourhood. -/
@[reassoc (attr := simp)]
theorem residueFiberToInfinitesimalFiber_ι (n : ℕ) :
    f.residueFiberToInfinitesimalFiber hJ n ≫ (𝔛).ι n =
      f.residueFiberToInfinitesimalFiber hJ (n + 1) := by
  apply (cancel_mono (toScheme X K (n + 1))).mp
  rw [Category.assoc, ι_toScheme, residueFiberToInfinitesimalFiber_toScheme,
    residueFiberToInfinitesimalFiber_toScheme]

/-- The maps from the residue-field fibres to the infinitesimal fibres are natural in
morphisms of schemes over the base ring. -/
@[reassoc]
theorem residueFiberToInfinitesimalFiber_naturality {Y : Scheme.{u}}
    {f' : Y ⟶ Spec (.of R)} (v : X ⟶ Y) (hv : v ≫ f' = f) (n : ℕ) :
    genericFiberMapOfHom R (ResidueField R) v hv ≫ f'.residueFiberToInfinitesimalFiber hJ n =
      f.residueFiberToInfinitesimalFiber hJ n ≫
        (map (I := K) (J := (ofIdealSpec (R := CommRingCat.of R) J).comap f') v
          (by rw [← comap_comp, hv])).app n := by
  apply (cancel_mono (toScheme Y ((ofIdealSpec (R := CommRingCat.of R) J).comap f') n)).mp
  rw [Category.assoc, Category.assoc, residueFiberToInfinitesimalFiber_toScheme,
    map_app_toScheme, residueFiberToInfinitesimalFiber_toScheme_assoc]
  exact genericFiberMapOfHom_genericFiberι R (ResidueField R) v hv

end AlgebraicGeometry.Scheme.Hom
