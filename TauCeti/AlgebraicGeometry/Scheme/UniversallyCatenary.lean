/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.RingTheory.UniversallyCatenary
import TauCeti.AlgebraicGeometry.Scheme.LocalProperty

/-!
# Universally catenary schemes

Universal catenarity of affine neighbourhoods can be checked on any affine open cover
or any open cover. It passes to open subschemes and recovers the ring property on spectra.

We use the affine cover criterion in the Stacks Project, Lemma 29.17.2 (Tag 02J9),
equivalent to Definition 29.17.1 (Tag 02J8) for locally Noetherian schemes.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Excellence

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A scheme is universally catenary if every point has an affine neighbourhood
with universally catenary coordinate ring. -/
class IsUniversallyCatenaryScheme (X : Scheme.{u}) : Prop where
  /-- Existence of a universally catenary affine neighbourhood at each point. -/
  exists_affine (x : X) : ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ IsUniversallyCatenary Γ(X, U)

/-- A scheme is universally catenary exactly when every affine open has
universally catenary coordinate ring. -/
theorem isUniversallyCatenaryScheme_iff_forall_affineOpens :
    IsUniversallyCatenaryScheme X ↔ ∀ U : X.affineOpens, IsUniversallyCatenary Γ(X, U) := by
  rw [X.forall_affineOpens_iff_forall_exists_of_localization IsUniversallyCatenary
    (fun e _ ↦ e.isUniversallyCatenary) (fun _ _ ↦ inferInstance)
    (fun hs h ↦ (isUniversallyCatenary_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)]
  exact ⟨fun h ↦ h.exists_affine, fun h ↦ ⟨h⟩⟩

/-- Affine opens in a universally catenary scheme have universally catenary section rings. -/
instance IsUniversallyCatenaryScheme.component [IsUniversallyCatenaryScheme X] (U : X.affineOpens) :
    IsUniversallyCatenary Γ(X, U) :=
  isUniversallyCatenaryScheme_iff_forall_affineOpens.mp inferInstance U

/-- Every universally catenary scheme is locally Noetherian. -/
instance IsUniversallyCatenaryScheme.isLocallyNoetherian [IsUniversallyCatenaryScheme X] :
    IsLocallyNoetherian X :=
  ⟨fun U ↦ (IsUniversallyCatenaryScheme.component U).isNoetherianRing⟩

/-- An open immersion into a universally catenary scheme has universally catenary source. -/
theorem isUniversallyCatenaryScheme_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    [IsUniversallyCatenaryScheme Y] : IsUniversallyCatenaryScheme X := by
  apply isUniversallyCatenaryScheme_iff_forall_affineOpens.mpr
  exact Scheme.forall_affineOpens_of_isOpenImmersion IsUniversallyCatenary
    (fun e _ ↦ e.isUniversallyCatenary) f IsUniversallyCatenaryScheme.component

instance IsUniversallyCatenaryScheme.opens [IsUniversallyCatenaryScheme X] (U : X.Opens) :
    IsUniversallyCatenaryScheme U :=
  isUniversallyCatenaryScheme_of_isOpenImmersion U.ι

/-- Universal catenarity can be tested on any affine open cover. -/
theorem isUniversallyCatenaryScheme_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.affineOpens)
    (hU : (⨆ i, U i : X.Opens) = ⊤) :
    IsUniversallyCatenaryScheme X ↔ ∀ i, IsUniversallyCatenary Γ(X, U i) :=
  isUniversallyCatenaryScheme_iff_forall_affineOpens.trans
    (Scheme.forall_affineOpens_iff_of_iSup_eq_top IsUniversallyCatenary
      (fun e _ ↦ e.isUniversallyCatenary) (fun _ _ ↦ inferInstance)
      (fun hs h ↦ (isUniversallyCatenary_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)
      U hU)

/-- Universal catenarity passes to members of an open cover. -/
instance IsUniversallyCatenaryScheme.openCover [IsUniversallyCatenaryScheme X]
    (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    IsUniversallyCatenaryScheme (𝒰.X i) :=
  isUniversallyCatenaryScheme_of_isOpenImmersion (𝒰.f i)

/-- Universal catenarity can be tested on any open cover. -/
theorem isUniversallyCatenaryScheme_iff_openCover (𝒰 : X.OpenCover) :
    IsUniversallyCatenaryScheme X ↔ ∀ i, IsUniversallyCatenaryScheme (𝒰.X i) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    ⟨Scheme.forall_exists_affineOpen_of_openCover IsUniversallyCatenary
      (fun e _ ↦ e.isUniversallyCatenary) 𝒰 (fun i ↦ (h i).exists_affine)⟩⟩

/-- The spectrum is universally catenary exactly when its coordinate ring is. -/
@[simp] theorem isUniversallyCatenaryScheme_Spec_iff (R : CommRingCat.{u}) :
    IsUniversallyCatenaryScheme (Spec R) ↔ IsUniversallyCatenary R :=
  isUniversallyCatenaryScheme_iff_forall_affineOpens.trans
    (Scheme.forall_affineOpens_Spec_iff IsUniversallyCatenary
      (fun e _ ↦ e.isUniversallyCatenary) (fun _ _ ↦ inferInstance)
      (fun hs h ↦ (isUniversallyCatenary_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)
      R)

/-- The spectrum of a universally catenary ring is universally catenary. -/
instance isUniversallyCatenaryScheme_Spec (R : CommRingCat.{u}) [IsUniversallyCatenary R] :
    IsUniversallyCatenaryScheme (Spec R) :=
  (isUniversallyCatenaryScheme_Spec_iff R).mpr inferInstance

end TauCeti.AlgebraicGeometry
