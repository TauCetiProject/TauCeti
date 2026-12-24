/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# A roof from a quasi-coherent sheaf with a frame to a free sheaf

On a quasi-compact quasi-separated scheme `X`, let `M` be a quasi-coherent sheaf whose sections
over an affine open `D` have a basis over `Γ(X, D)` indexed by `Fin m`. The basis trivialises `M`
on the chart `Spec Γ(X, D) ≅ D`, and this trivialisation extends to finitely presented sheaves on
`X` (`Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair`). So `M` and the free
sheaf `𝒪_X^m` are linked by a roof `M ⟵ G ⟶ 𝒪_X^m` with `G` finitely presented, both morphisms
bijective on stalks at every point of `D`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exists_roof_free_of_basis`: a quasi-coherent sheaf with a frame
  of size `m` over an affine open `D` is linked to `𝒪_X^m` by a roof of finitely presented sheaves,
  bijective on stalks over `D`.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **A roof between a quasi-coherent sheaf and a free sheaf.** On a quasi-compact quasi-separated
scheme, let `M` be a quasi-coherent sheaf whose sections over an affine open `D` have a basis over
`Γ(X, D)` indexed by `Fin m`. Then `M` and the free sheaf `𝒪_X^m` receive morphisms `ψ₁ : G ⟶ M`
and `ψ₂ : G ⟶ 𝒪_X^m` from a finitely presented sheaf `G`, both bijective on stalks at every point
of `D`. The basis trivialises `M` on the chart `Spec Γ(X, D) ≅ D`, and this trivialisation extends
to finitely presented sheaves on `X`
(`Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair`). -/
theorem exists_roof_free_of_basis [CompactSpace X] [QuasiSeparatedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] {D : X.Opens} (hD : IsAffineOpen D) {m : ℕ}
    (b : Module.Basis (Fin m) Γ(X, D) Γ(M, D)) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ₁ : G ⟶ M)
      (ψ₂ : G ⟶ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))),
      ∀ x ∈ D, Function.Bijective (Hom.stalkₗ ψ₁ x) ∧ Function.Bijective (Hom.stalkₗ ψ₂ x) := by
  let j := hD.fromSpec
  have : IsOpenImmersion j := hD.isOpenImmersion_fromSpec
  -- On the chart `Spec Γ(X, D) ≅ D`, the basis `b` trivialises the restriction of `M`.
  let b' : Module.Basis (ULift.{u} (Fin m)) Γ(X, D) (moduleSpecΓFunctor.obj (M.restrict j)) :=
    (b.map (M.fromSpecSectionsEquiv hD)).reindex Equiv.ulift.symm
  let F : X.Modules := SheafOfModules.free (ULift.{u} (Fin m))
  let e : M.restrict j ≅ F.restrict j :=
    (asIso (M.restrict j).fromTildeΓ).symm ≪≫ (tilde.functor _).mapIso b'.repr.toModuleIso ≪≫
      tildeFinsupp _ ≪≫ (restrictFreeIso j _).symm
  obtain ⟨G, _, ψ₁, ψ₂, _, h₁, h₂⟩ :=
    exists_isFinitePresentation_restrictFunctor_map_eq_pair j e.inv
      (𝟙 (F.restrict j))
  -- Both morphisms restrict to isomorphisms over `D`, the image of the chart.
  refine ⟨G, inferInstance, ψ₁, ψ₂, fun x hx ↦ ?_⟩
  have hx' : x ∈ j.opensRange := by rwa [hD.opensRange_fromSpec]
  have : IsIso ((restrictFunctor j).map ψ₁) := by rw [h₁]; infer_instance
  have : IsIso ((restrictFunctor j).map ψ₂) := by rw [h₂]; infer_instance
  exact ⟨Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map j _ hx',
    Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map j _ hx'⟩

end AlgebraicGeometry.Scheme.Modules
