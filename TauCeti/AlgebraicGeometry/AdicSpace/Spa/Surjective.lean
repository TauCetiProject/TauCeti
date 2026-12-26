/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.RingTheory.Huber.Pair.Uniform
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-!
# Morphisms of Huber pairs surjective on adic spectra

By Wedhorn's valuative description of the plus ring (*Adic Spaces*, Proposition 7.52(1)),
surjectivity on spectra lets us recover the source plus ring by pullback. For a uniform
Tate source, this also recovers the topology, since scalings of the plus ring form a
neighborhood basis at zero.
-/

public section

namespace TauCeti.Huber.Pair.Hom

open ValuationSpectrum Topology Filter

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

/-- For a uniform Tate source, surjectivity on spectra implies that the source carries
the topology induced by the underlying ring map. -/
theorem isInducing_of_surjective_spaComap [IsTateRing A] [IsUniform A] {U : Pair A}
    (f : U.Hom V) (hf : Function.Surjective f.spaComap) : IsInducing f.toRingHom := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr <| le_antisymm
    (map_zero f.toRingHom ▸ f.continuous_toRingHom.tendsto 0).le_comap ?_
  intro W hW
  obtain ⟨D, hD, hDW⟩ := isBounded_iff.mp U.isRingOfIntegralElements.isBounded W hW
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := (hϖ.isTopologicallyNilpotent.eventually_mem hD).exists
  let u := (hϖ.isUnit.pow n).unit
  refine Filter.mem_comap.mpr ⟨(fun y ↦ f.toRingHom (↑u⁻¹ : A) * y) ⁻¹' (V.plus : Set B),
    (V.isRingOfIntegralElements.isOpen.preimage
      (continuous_const.mul continuous_id)).mem_nhds (by simp), fun x hx ↦ ?_⟩
  have hx' : (↑u⁻¹ : A) * x ∈ U.plus := by
    rw [← f.comap_plus_of_surjective_spaComap hf, Subring.mem_comap, map_mul]
    exact hx
  exact hDW ⟨(u : A), hn, _, hx', Units.mul_inv_cancel_left u x⟩

end TauCeti.Huber.Pair.Hom
