/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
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
  obtain ⟨s₁, s₂, s₃, s₄, a, b, hmul, hlift⟩ := φ.exists_unit_lift_data_of_finite_surjective
    (i.app_surjective (f ⁻¹ᵁ U₀) (hU₀.preimage f)) (hU₀.primeIdealOf ⟨z, hz₀⟩).asIdeal u₀
  let s : (hU₀.primeIdealOf ⟨z, hz₀⟩).asIdeal.primeCompl := ⟨s₁.val * s₂.val * s₃.val * s₄.val,
    mul_mem (mul_mem (mul_mem s₁.property s₂.property) s₃.property) s₄.property⟩
  let V : Z.Opens := Z.basicOpen s.val
  let ρX := X.presheaf.map (homOfLE (f.preimage_mono (Z.basicOpen_le s.val))).op
  let ρW := W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono (Z.basicOpen_le s.val)))).op
  have hu1 := f.isUnit_res_app_of_dvd_basicOpen (s := s.val) (t := s₁.val)
    ⟨↑s₂ * ↑s₃ * ↑s₄, by dsimp [s]; ring⟩
  have hu2 := f.isUnit_res_app_of_dvd_basicOpen (s := s.val) (t := s₂.val)
    ⟨↑s₁ * ↑s₃ * ↑s₄, by dsimp [s]; ring⟩
  have hu3 := f.isUnit_res_app_of_dvd_basicOpen (s := s.val) (t := s₃.val)
    ⟨↑s₁ * ↑s₂ * ↑s₄, by dsimp [s]; ring⟩
  have hu4W := (f.isUnit_res_app_of_dvd_basicOpen (s := s.val) (t := s₄.val)
    ⟨↑s₁ * ↑s₂ * ↑s₃, by dsimp [s]; ring⟩).map (i.app (f ⁻¹ᵁ V)).hom
  have ha_unit : IsUnit (ρX a) := isUnit_of_mul_isUnit_left
    ((hu3.mul_left_cancel (by simpa only [map_mul, Algebra.algebraMap_eq_smul_one,
      RingHom.algebraMap_toAlgebra] using congrArg ρX hmul)).symm ▸ hu1.mul hu2)
  have hnatW (x : Γ(X, f ⁻¹ᵁ U₀)) : ρW (i.app (f ⁻¹ᵁ U₀) x) = i.app (f ⁻¹ᵁ V) (ρX x) :=
    congrArg (fun k : Γ(X, f ⁻¹ᵁ U₀) ⟶ Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ V) ↦ k x)
      (i.naturality (homOfLE (f.preimage_mono (Z.basicOpen_le s.val))).op).symm
  have hliftV : i.app (f ⁻¹ᵁ V) (ρX a) = ρW u₀.val * i.app (f ⁻¹ᵁ V) (ρX (f.app U₀ s₁.val)) :=
    hu4W.mul_left_cancel (by simpa only [map_mul, hnatW, hφ, Algebra.algebraMap_eq_smul_one,
      RingHom.algebraMap_toAlgebra, CommRingCat.comp_apply] using congrArg ρW hlift)
  refine ⟨V, (Z.basicOpen_le s.val).trans hU₀U,
    (hU₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨z, hz₀⟩ s.val).mpr s.property,
    ha_unit.unit * hu1.unit⁻¹, ?_⟩
  rw [Units.val_mul, IsUnit.unit_spec]
  rw [map_mul, hliftV, mul_assoc, ← map_mul, hu1.mul_val_inv, map_one, mul_one]
  exact (congrArg (fun k : Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U) ⟶ Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ V) ↦ k u.val)
    (W.presheaf.map_comp (homOfLE (i.preimage_mono (f.preimage_mono hU₀U))).op
      (homOfLE (i.preimage_mono (f.preimage_mono (Z.basicOpen_le s.val)))).op)).symm

end AlgebraicGeometry.Scheme.Opens
