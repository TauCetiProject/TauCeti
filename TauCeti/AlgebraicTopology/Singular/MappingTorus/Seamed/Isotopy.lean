/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.Topology.MappingTorus.Isotopy

/-!
# Torus classes of loops of seamed paths along an ambient isotopy

Let `Φ` be an ambient isotopy of `F` and `φ, ψ : F ≃ₜ F` with `ψ = Φ_1 ∘ φ`. Transport along the
isotopy, `γ ↦ (t ↦ Φ_t (γ t))`, identifies the `φ`-seamed paths with the `ψ`-seamed paths
(`TauCeti.SeamedPath.isotopyHomeomorph`), and `[x, t] ↦ [Φ_t x, t]` identifies the mapping tori
`Y_φ` and `Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`). The section of a transported seamed
path is the image of the section of the path
(`TauCeti.SeamedPath.sectionLoop_isotopyHomeomorph`), so a transported loop of seamed paths sweeps
out the image of the torus swept out by the loop. Its torus class is therefore the image of the
torus class of the loop under `Y_φ ≃ₜ Y_ψ`, with no sign
(`TauCeti.SeamedPath.torusClassHom_ofMul_map_isotopyHomeomorph`).

This is the law by which the periods of the Floer theory of `ψ` are read from those of `φ` when
`ψ` is a Hamiltonian deformation of `φ`. It differs from reversal of seamed paths, which reverses
the orientation of the swept torus
(`TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`).

## Main results

* `TauCeti.SeamedPath.torusClassHom_ofMul_map_isotopyHomeomorph`: the torus class of a loop of
  seamed paths transported along an isotopy is the image of its torus class under
  `Y_φ ≃ₜ Y_ψ`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TauCeti.SeamedPath

variable {F : Type} [TopologicalSpace F] (Φ : AmbientIsotopy F) {φ ψ : F ≃ₜ F}

/-- **The torus class of a loop of seamed paths transported along an isotopy.** For an ambient
isotopy `Φ` with `Φ_1 ∘ φ = ψ`, the torus class of the transport `s ↦ (t ↦ Φ_t (γ_s t))` of a loop
`s ↦ γ_s` of `φ`-seamed paths at `γ` is the image of the torus class of the loop under
`Y_φ ≃ₜ Y_ψ`, `[x, t] ↦ [Φ_t x, t]` (`TauCeti.MappingTorus.isotopyHomeomorph`). -/
theorem torusClassHom_ofMul_map_isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x)
    (γ : SeamedPath φ) (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom ψ (isotopyHomeomorph Φ h γ) (Additive.ofMul (HomotopyGroup.map
        (isotopyHomeomorph Φ h).toContinuousMap rfl a.toMul)) =
      ContinuousMap.singularHomologyMap ℤ 2 (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap
        (torusClassHom φ γ a) := by
  -- Transport followed by the free loop of the section is the free loop of the section followed
  -- by the homeomorphism of mapping tori.
  let P : C(C(Circle, MappingTorus φ), C(Circle, MappingTorus ψ)) :=
    ⟨(MappingTorus.isotopyHomeomorph Φ h).toContinuousMap.comp,
      ContinuousMap.continuous_postcomp _⟩
  have hcomp : (sectionLoop ψ).comp (isotopyHomeomorph Φ h).toContinuousMap =
      P.comp (sectionLoop φ) :=
    ContinuousMap.ext fun γ ↦ sectionLoop_isotopyHomeomorph Φ h γ
  have hmap : HomotopyGroup.map (sectionLoop ψ) rfl
        (HomotopyGroup.map (isotopyHomeomorph Φ h).toContinuousMap rfl a.toMul) =
      HomotopyGroup.map P (sectionLoop_isotopyHomeomorph Φ h γ).symm
        (HomotopyGroup.map (sectionLoop φ) rfl a.toMul) :=
    (HomotopyGroup.map_comp_apply _ _ _ _ _).trans <|
      (HomotopyGroup.map_congr hcomp _ _ _).trans (HomotopyGroup.map_comp_apply _ _ _ _ _).symm
  -- The basepoint proofs `rfl` are only type-correct at default transparency, so the goal is
  -- rewritten through `congrArg` rather than `rw`.
  refine (torusClassHom_apply ψ _ _).trans <|
    (congrArg (fun b ↦ freeLoopTorusClassHom (MappingTorus ψ)
      (sectionLoop ψ (isotopyHomeomorph Φ h γ)) (Additive.ofMul b)) hmap).trans ?_
  exact (freeLoopTorusClassHom_map (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap _ _).trans
    (congrArg (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap) (torusClassHom_apply φ γ a).symm)

end TauCeti.SeamedPath
