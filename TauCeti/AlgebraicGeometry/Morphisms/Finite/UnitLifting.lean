/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.LocalRing.RingHom.UnitLifting

/-!
# Local lifting of units along closed immersions

After shrinking around a point of the base of a finite morphism, every unit on a closed
subscheme lifts to a unit on the whole preimage.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

variable {W X Z : Scheme.{u}} {i : W ⟶ X} {f : X ⟶ Z}

/-- **Local unit lifting along a closed immersion over a finite morphism.** Given a finite
morphism `f : X ⟶ Z`, a closed immersion `i : W ⟶ X`, an open `U ⊆ Z`, a point `z ∈ U`, and a
unit `u` on `i ⁻¹ᵁ f ⁻¹ᵁ U`, there is a smaller open neighbourhood `V ⊆ U` of `z` on which `u`
lifts to a unit on `f ⁻¹ᵁ V`. -/
theorem exists_open_mem_unit_lift [IsFinite f] [IsClosedImmersion i]
    (U : Z.Opens) {z : Z} (hz : z ∈ U) (u : Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U)ˣ) :
    ∃ (V : Z.Opens) (hVU : V ≤ U), z ∈ V ∧
      ∃ v : Γ(X, f ⁻¹ᵁ V)ˣ,
        i.app (f ⁻¹ᵁ V) v.val =
          W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono hVU))).op u.val := by
  obtain ⟨U₀, hU₀, hz₀, hU₀U⟩ := exists_isAffineOpen_mem_and_subset hz
  let _ : Algebra Γ(Z, U₀) Γ(X, f ⁻¹ᵁ U₀) := (f.app U₀).hom.toAlgebra
  let _ : Algebra Γ(Z, U₀) Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U₀) := (f.app U₀ ≫ i.app (f ⁻¹ᵁ U₀)).hom.toAlgebra
  have _ : Module.Finite Γ(Z, U₀) Γ(X, f ⁻¹ᵁ U₀) := f.finite_app U₀ hU₀
  let φ : Γ(X, f ⁻¹ᵁ U₀) →ₐ[Γ(Z, U₀)] Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U₀) :=
    { (i.app (f ⁻¹ᵁ U₀)).hom with commutes' := fun _ ↦ rfl }
  have hφ (x) : φ x = i.app (f ⁻¹ᵁ U₀) x := rfl
  let u₀ := Units.map
    (W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono hU₀U))).op).hom.toMonoidHom u
  obtain ⟨s₁, s₂, s₃, a, hdvd, hlift⟩ := φ.exists_dvd_algebraMap_and_mul_apply_eq_mul_unit
    (i.app_surjective (f ⁻¹ᵁ U₀) (hU₀.preimage f)) (hU₀.primeIdealOf ⟨z, hz₀⟩).asIdeal u₀
  let s : (hU₀.primeIdealOf ⟨z, hz₀⟩).asIdeal.primeCompl := ⟨s₁.val * s₂.val * s₃.val,
    mul_mem (mul_mem s₁.property s₂.property) s₃.property⟩
  let V : Z.Opens := Z.basicOpen s.val
  let ρX := X.presheaf.map (homOfLE (f.preimage_mono (Z.basicOpen_le s.val))).op
  let ρW := W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono (Z.basicOpen_le s.val)))).op
  have hs : IsUnit (ρX (f.app U₀ s.val)) := by
    apply X.isUnit_res_of_le_basicOpen (f.app U₀ s.val)
    rw [← f.preimage_basicOpen]
  dsimp only [s] at hs
  simp only [map_mul, IsUnit.mul_iff] at hs
  obtain ⟨⟨hu₁, hu₂⟩, hu₃⟩ := hs
  have hu₃W := hu₃.map (i.app (f ⁻¹ᵁ V)).hom
  have ha_unit : IsUnit (ρX a) := isUnit_of_dvd_unit (map_dvd ρX.hom hdvd) hu₂
  have hnatW (x : Γ(X, f ⁻¹ᵁ U₀)) : ρW (i.app (f ⁻¹ᵁ U₀) x) = i.app (f ⁻¹ᵁ V) (ρX x) :=
    congrArg (fun k : Γ(X, f ⁻¹ᵁ U₀) ⟶ Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ V) ↦ k x)
      (i.naturality (homOfLE (f.preimage_mono (Z.basicOpen_le s.val))).op).symm
  have hlift₀ : i.app (f ⁻¹ᵁ U₀) (f.app U₀ s₃.val) * i.app (f ⁻¹ᵁ U₀) a =
      i.app (f ⁻¹ᵁ U₀) (f.app U₀ s₃.val) * (u₀.val * i.app (f ⁻¹ᵁ U₀) (f.app U₀ s₁.val)) := by
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply, hφ]
      using hlift
  have hliftV : i.app (f ⁻¹ᵁ V) (ρX a) = ρW u₀.val * i.app (f ⁻¹ᵁ V) (ρX (f.app U₀ s₁.val)) := by
    have h := congrArg ρW hlift₀
    rw [map_mul, map_mul, map_mul, hnatW, hnatW, hnatW] at h
    exact hu₃W.mul_left_cancel h
  refine ⟨V, (Z.basicOpen_le s.val).trans hU₀U,
    (hU₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨z, hz₀⟩ s.val).mpr s.property,
    ha_unit.unit * hu₁.unit⁻¹, ?_⟩
  rw [Units.val_mul, IsUnit.unit_spec]
  rw [map_mul, hliftV, mul_assoc, ← map_mul, hu₁.mul_val_inv, map_one, mul_one]
  exact (congrArg (fun k : Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U) ⟶ Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ V) ↦ k u.val)
    (W.presheaf.map_comp (homOfLE (i.preimage_mono (f.preimage_mono hU₀U))).op
      (homOfLE (i.preimage_mono (f.preimage_mono (Z.basicOpen_le s.val)))).op)).symm

end AlgebraicGeometry.Scheme.Opens
