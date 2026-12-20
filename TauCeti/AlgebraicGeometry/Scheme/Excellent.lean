/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.RingTheory.RegularLocalRing.Excellent
import TauCeti.AlgebraicGeometry.Scheme.LocalProperty

/-!
# Excellent schemes

A scheme is quasi-excellent, excellent or universally catenary if every point has an affine
neighbourhood whose coordinate ring has the corresponding property. Each condition can
be tested on any affine open cover or any open cover. It passes to open subschemes and recovers
the ring condition on spectra. In particular, excellence amounts to quasi-excellence
together with universal catenarity, even when the two conditions are initially known on
different covers.

See the Stacks Project, Definition 29.20.1 and Lemma 29.20.5.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Excellence

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A scheme is quasi-excellent if every point has an affine neighbourhood
with quasi-excellent coordinate ring. -/
class IsQuasiExcellentScheme (X : Scheme.{u}) : Prop where
  /-- Existence of a quasi-excellent affine neighbourhood at each point. -/
  exists_affine (x : X) : ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ IsQuasiExcellentRing Γ(X, U)

/-- A scheme is quasi-excellent exactly when every affine open has
quasi-excellent coordinate ring. -/
theorem isQuasiExcellentScheme_iff_forall_affineOpens :
    IsQuasiExcellentScheme X ↔ ∀ U : X.affineOpens, IsQuasiExcellentRing Γ(X, U) := by
  rw [X.forall_affineOpens_iff_forall_exists_of_localization IsQuasiExcellentRing
    (fun e _ ↦ e.isQuasiExcellentRing) (fun _ _ ↦ inferInstance)
    (fun hs h ↦ (isQuasiExcellentRing_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)]
  exact ⟨fun h ↦ h.exists_affine, fun h ↦ ⟨h⟩⟩

/-- Affine opens in a quasi-excellent scheme have quasi-excellent section rings. -/
instance IsQuasiExcellentScheme.component [IsQuasiExcellentScheme X] (U : X.affineOpens) :
    IsQuasiExcellentRing Γ(X, U) :=
  isQuasiExcellentScheme_iff_forall_affineOpens.mp inferInstance U

/-- Every quasi-excellent scheme is locally Noetherian. -/
instance IsQuasiExcellentScheme.isLocallyNoetherian [IsQuasiExcellentScheme X] :
    IsLocallyNoetherian X :=
  ⟨fun U ↦ (IsQuasiExcellentScheme.component U).isNoetherianRing⟩

/-- An open immersion into a quasi-excellent scheme has quasi-excellent source. -/
theorem isQuasiExcellentScheme_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    [IsQuasiExcellentScheme Y] : IsQuasiExcellentScheme X := by
  apply isQuasiExcellentScheme_iff_forall_affineOpens.mpr
  exact Scheme.forall_affineOpens_of_isOpenImmersion IsQuasiExcellentRing
    (fun e _ ↦ e.isQuasiExcellentRing) f IsQuasiExcellentScheme.component

instance IsQuasiExcellentScheme.opens [IsQuasiExcellentScheme X] (U : X.Opens) :
    IsQuasiExcellentScheme U :=
  isQuasiExcellentScheme_of_isOpenImmersion U.ι

/-- Quasi-excellence can be tested on any affine open cover. -/
theorem isQuasiExcellentScheme_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.affineOpens)
    (hU : (⨆ i, U i : X.Opens) = ⊤) :
    IsQuasiExcellentScheme X ↔ ∀ i, IsQuasiExcellentRing Γ(X, U i) :=
  isQuasiExcellentScheme_iff_forall_affineOpens.trans
    (Scheme.forall_affineOpens_iff_of_iSup_eq_top IsQuasiExcellentRing
      (fun e _ ↦ e.isQuasiExcellentRing) (fun _ _ ↦ inferInstance)
      (fun hs h ↦ (isQuasiExcellentRing_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)
      U hU)

/-- Quasi-excellence passes to members of an open cover. -/
instance IsQuasiExcellentScheme.openCover [IsQuasiExcellentScheme X]
    (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    IsQuasiExcellentScheme (𝒰.X i) :=
  isQuasiExcellentScheme_of_isOpenImmersion (𝒰.f i)

/-- Quasi-excellence can be tested on any open cover. -/
theorem isQuasiExcellentScheme_iff_openCover (𝒰 : X.OpenCover) :
    IsQuasiExcellentScheme X ↔ ∀ i, IsQuasiExcellentScheme (𝒰.X i) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    ⟨Scheme.forall_exists_affineOpen_of_openCover IsQuasiExcellentRing
      (fun e _ ↦ e.isQuasiExcellentRing) 𝒰 (fun i ↦ (h i).exists_affine)⟩⟩

/-- The spectrum is quasi-excellent exactly when its coordinate ring is. -/
@[simp] theorem isQuasiExcellentScheme_Spec_iff (R : CommRingCat.{u}) :
    IsQuasiExcellentScheme (Spec R) ↔ IsQuasiExcellentRing R :=
  isQuasiExcellentScheme_iff_forall_affineOpens.trans
    (Scheme.forall_affineOpens_Spec_iff IsQuasiExcellentRing
      (fun e _ ↦ e.isQuasiExcellentRing) (fun _ _ ↦ inferInstance)
      (fun hs h ↦ (isQuasiExcellentRing_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)
      R)

/-- The spectrum of a quasi-excellent ring is quasi-excellent. -/
instance isQuasiExcellentScheme_Spec (R : CommRingCat.{u}) [IsQuasiExcellentRing R] :
    IsQuasiExcellentScheme (Spec R) :=
  (isQuasiExcellentScheme_Spec_iff R).mpr inferInstance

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

/-- A scheme is excellent if every point has an affine neighbourhood
with excellent coordinate ring. -/
class IsExcellentScheme (X : Scheme.{u}) : Prop where
  /-- Existence of an excellent affine neighbourhood at each point. -/
  exists_affine (x : X) : ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ IsExcellentRing Γ(X, U)

/-- A scheme is excellent exactly when every affine open has
excellent coordinate ring. -/
theorem isExcellentScheme_iff_forall_affineOpens :
    IsExcellentScheme X ↔ ∀ U : X.affineOpens, IsExcellentRing Γ(X, U) := by
  rw [X.forall_affineOpens_iff_forall_exists_of_localization IsExcellentRing
    (fun e _ ↦ e.isExcellentRing) (fun _ _ ↦ inferInstance)
    (fun hs h ↦ (isExcellentRing_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)]
  exact ⟨fun h ↦ h.exists_affine, fun h ↦ ⟨h⟩⟩

/-- Affine opens in an excellent scheme have excellent section rings. -/
instance IsExcellentScheme.component [IsExcellentScheme X] (U : X.affineOpens) :
    IsExcellentRing Γ(X, U) :=
  isExcellentScheme_iff_forall_affineOpens.mp inferInstance U

/-- An open immersion into an excellent scheme has excellent source. -/
theorem isExcellentScheme_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    [IsExcellentScheme Y] : IsExcellentScheme X := by
  apply isExcellentScheme_iff_forall_affineOpens.mpr
  exact Scheme.forall_affineOpens_of_isOpenImmersion IsExcellentRing
    (fun e _ ↦ e.isExcellentRing) f IsExcellentScheme.component

instance IsExcellentScheme.opens [IsExcellentScheme X] (U : X.Opens) :
    IsExcellentScheme U :=
  isExcellentScheme_of_isOpenImmersion U.ι

/-- Excellence can be tested on any affine open cover. -/
theorem isExcellentScheme_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.affineOpens)
    (hU : (⨆ i, U i : X.Opens) = ⊤) :
    IsExcellentScheme X ↔ ∀ i, IsExcellentRing Γ(X, U i) :=
  isExcellentScheme_iff_forall_affineOpens.trans
    (Scheme.forall_affineOpens_iff_of_iSup_eq_top IsExcellentRing
      (fun e _ ↦ e.isExcellentRing) (fun _ _ ↦ inferInstance)
      (fun hs h ↦ (isExcellentRing_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)
      U hU)

/-- Excellence passes to members of an open cover. -/
instance IsExcellentScheme.openCover [IsExcellentScheme X]
    (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    IsExcellentScheme (𝒰.X i) :=
  isExcellentScheme_of_isOpenImmersion (𝒰.f i)

/-- Excellence can be tested on any open cover. -/
theorem isExcellentScheme_iff_openCover (𝒰 : X.OpenCover) :
    IsExcellentScheme X ↔ ∀ i, IsExcellentScheme (𝒰.X i) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    ⟨Scheme.forall_exists_affineOpen_of_openCover IsExcellentRing
      (fun e _ ↦ e.isExcellentRing) 𝒰 (fun i ↦ (h i).exists_affine)⟩⟩

/-- The spectrum is excellent exactly when its coordinate ring is. -/
@[simp] theorem isExcellentScheme_Spec_iff (R : CommRingCat.{u}) :
    IsExcellentScheme (Spec R) ↔ IsExcellentRing R :=
  isExcellentScheme_iff_forall_affineOpens.trans
    (Scheme.forall_affineOpens_Spec_iff IsExcellentRing
      (fun e _ ↦ e.isExcellentRing) (fun _ _ ↦ inferInstance)
      (fun hs h ↦ (isExcellentRing_iff_of_span_eq_top hs).mpr fun f hf ↦ h ⟨f, hf⟩)
      R)

/-- The spectrum of an excellent ring is excellent. -/
instance isExcellentScheme_Spec (R : CommRingCat.{u}) [IsExcellentRing R] :
    IsExcellentScheme (Spec R) :=
  (isExcellentScheme_Spec_iff R).mpr inferInstance

/-- A scheme is excellent precisely when it is quasi-excellent and universally catenary. -/
theorem isExcellentScheme_iff :
    IsExcellentScheme X ↔ IsQuasiExcellentScheme X ∧ IsUniversallyCatenaryScheme X := by
  simp only [isExcellentScheme_iff_forall_affineOpens,
    isQuasiExcellentScheme_iff_forall_affineOpens,
    isUniversallyCatenaryScheme_iff_forall_affineOpens, isExcellentRing_iff, forall_and]

/-- Every excellent scheme is quasi-excellent. -/
instance IsExcellentScheme.isQuasiExcellentScheme [h : IsExcellentScheme X] :
    IsQuasiExcellentScheme X :=
  (isExcellentScheme_iff.mp h).1

/-- Every excellent scheme is universally catenary. -/
instance IsExcellentScheme.isUniversallyCatenaryScheme [h : IsExcellentScheme X] :
    IsUniversallyCatenaryScheme X :=
  (isExcellentScheme_iff.mp h).2

example [IsExcellentScheme X] : IsLocallyNoetherian X := inferInstance

example (k : Type u) [Field k] [PerfectField k] :
    IsExcellentScheme (Spec (CommRingCat.of k)) :=
  inferInstance

end TauCeti.AlgebraicGeometry
