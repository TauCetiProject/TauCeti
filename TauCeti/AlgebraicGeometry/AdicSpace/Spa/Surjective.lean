/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-!
# Morphisms of Huber pairs surjective on adic spectra

By Wedhorn's valuative description of the plus ring (*Adic Spaces*, Proposition 7.52(1)),
surjectivity on spectra lets us recover the source plus ring by pullback.
-/

public section

namespace TauCeti.Huber.Pair.Hom

open ValuationSpectrum

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {V : Pair B}

/-- A morphism surjective on adic spectra reflects membership in the plus ring. -/
theorem comap_plus_of_surjective_spaComap [IsHuberRing A] {U : Pair A} (f : U.Hom V)
    (hf : Function.Surjective f.spaComap) : V.plus.comap f.toRingHom = U.plus := by
  refine le_antisymm (fun a ha ↦ U.isRingOfIntegralElements.mem_of_forall_vle_one fun v hv ↦ ?_)
    (fun a ha ↦ f.map_mem_plus a ha)
  obtain ⟨w, hw⟩ := hf ⟨v, hv⟩
  have he : (f.spaComap w).val = v := congrArg Subtype.val hw
  rw [spaComap_val] at he
  rw [← he, comap_vle, map_one]
  exact ((mem_spa_iff _ _).mp w.property).2 _ ha

end TauCeti.Huber.Pair.Hom
