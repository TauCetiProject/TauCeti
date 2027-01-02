/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Extending morphisms of sheaves over an open subscheme to roofs

A morphism `φ` from the restriction of a coherent module `F` to that of a quasi-coherent module `G`,
over an open subscheme of a Noetherian scheme, need not extend to a morphism `F ⟶ G`. It extends to
a roof `F ← H → G` with `H` coherent: over the open subscheme the first leg is an isomorphism and
the second leg is the first followed by `φ`, and `H` is supported in the union of the supports of
`F` and `G`. If `φ` is an isomorphism, both legs are bijective on stalks at the points of the open
subscheme. The module `H` is the image in `F ⊞ G` of a coherent module whose restriction to the open
subscheme is the graph of `φ`.

On a quasi-compact quasi-separated scheme `X`, let `M` be a quasi-coherent sheaf whose sections
over an affine open `D` have a basis over `Γ(X, D)` indexed by `Fin m`. The basis trivialises `M`
on the chart `Spec Γ(X, D) ≅ D`, and this trivialisation extends to finitely presented sheaves on
`X` (`Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair`). So `M` and the free
sheaf `𝒪_X^m` are linked by a roof `M ⟵ G ⟶ 𝒪_X^m` with `G` finitely presented, both morphisms
bijective on stalks at every point of `D`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_roof_of_restrict_hom`: the roof of a morphism.
* `AlgebraicGeometry.Scheme.Modules.exists_roof_of_restrict_iso`: the roof of an isomorphism.
* `AlgebraicGeometry.Scheme.Modules.exists_roof_kernel_cokernel_of_restrict_iso`: the step of a
  Noetherian induction on the support. On a Noetherian scheme, coherent modules supported in `T`
  that are isomorphic near `ξ` are linked by a roof whose kernels and cokernels have any property
  that holds for the coherent modules supported in `T` with zero stalk at `ξ`.
* `AlgebraicGeometry.Scheme.Modules.exists_roof_free_of_basis`: a quasi-coherent sheaf with a frame
  of size `m` over an affine open `D` is linked to `𝒪_X^m` by a roof `M ⟵ G ⟶ 𝒪_X^m` with `G`
  finitely presented, both morphisms bijective on stalks over `D`.

## References

* [The Stacks Project, Lemma 28.23.4, Tag 01PI](https://stacks.math.columbia.edu/tag/01PI), for
  the extension of coherent modules and their morphisms from open subschemes.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

section RestrictHom

variable {X U : Scheme.{u}} [IsNoetherian X] (j : U ⟶ X) [IsOpenImmersion j] {F G : X.Modules}
  [F.IsFinitePresentation] [G.IsQuasicoherent]

/-- **Morphisms over an open subscheme extend to roofs.** Let `F` be a coherent and `G` a
quasi-coherent module on a Noetherian scheme `X`, and `φ : F|_U ⟶ G|_U` a morphism over an open
subscheme. There are a coherent module `H`, supported in the union of the supports of `F` and `G`,
and morphisms `a : H ⟶ F` and `b : H ⟶ G` such that `a|_U` is an isomorphism and `b|_U = a|_U ≫ φ`.
-/
theorem exists_roof_of_restrict_hom (φ : F.restrict j ⟶ G.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ F) (b : H ⟶ G),
      IsIso ((restrictFunctor j).map a) ∧
      (restrictFunctor j).map b = (restrictFunctor j).map a ≫ φ ∧
        ∀ x, Nontrivial (H.presheaf.stalk x) →
          Nontrivial (F.presheaf.stalk x) ∨ Nontrivial (G.presheaf.stalk x) := by
  obtain ⟨H', _, ψ₁, ψ₂, e, hψ₁, hψ₂⟩ :=
    exists_isFinitePresentation_restrictFunctor_map_eq_pair j (𝟙 (F.restrict j)) φ
  rw [Category.comp_id] at hψ₁
  -- Replace `H'` by its image in `F ⊞ G`, which has the right support.
  let ψ : H' ⟶ F ⊞ G := biprod.lift ψ₁ ψ₂
  have : (image ψ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image ψ)).isFinitePresentation
  -- Over `U`, the epimorphism `q` from `H'` to the image is the first factor of the isomorphism
  -- `ψ₁`, so `q` and the leg to `F` are isomorphisms.
  let q := (restrictFunctor j).map (factorThruImage ψ)
  have hq₁ : q ≫ (restrictFunctor j).map (image.ι ψ ≫ biprod.fst) = e.hom := by
    rw [← Functor.map_comp, image.fac_assoc, biprod.lift_fst, hψ₁]
  have hq₂ : q ≫ (restrictFunctor j).map (image.ι ψ ≫ biprod.snd) = e.hom ≫ φ := by
    rw [← Functor.map_comp, image.fac_assoc, biprod.lift_snd, hψ₂]
  have : IsSplitMono q := .mk' ⟨(restrictFunctor j).map (image.ι ψ ≫ biprod.fst) ≫ e.inv, by
    rw [reassoc_of% hq₁, e.hom_inv_id]⟩
  have : IsIso q := isIso_of_epi_of_isSplitMono q
  refine ⟨image ψ, inferInstance, image.ι ψ ≫ biprod.fst, image.ι ψ ≫ biprod.snd, ?_, ?_,
    fun x hx ↦ ?_⟩
  · have : IsIso (q ≫ (restrictFunctor j).map (image.ι ψ ≫ biprod.fst)) := by
      rw [hq₁]
      infer_instance
    exact .of_isIso_comp_left q _
  · rw [← cancel_epi q, hq₂, reassoc_of% hq₁]
  · have : Nontrivial ((F ⊞ G).presheaf.stalk x) :=
      (image.ι ψ).setOf_nontrivial_stalk_subset_of_mono hx
    by_contra! hFG
    have := hFG.1
    have := hFG.2
    have := subsingleton_stalk_biprod (M := F) (N := G) (y := x)
    exact false_of_nontrivial_of_subsingleton ((F ⊞ G).presheaf.stalk x)

/-- **Isomorphisms over an open subscheme extend to roofs.** Let `F` be a coherent and `G` a
quasi-coherent module on a Noetherian scheme `X`, and `e : F|_U ≅ G|_U` an isomorphism over an open
subscheme. There are a coherent module `H`, supported in the union of the supports of `F` and `G`,
and morphisms `a : H ⟶ F` and `b : H ⟶ G` that are bijective on stalks at the points of `U` and
satisfy `b|_U = a|_U ≫ e`. -/
theorem exists_roof_of_restrict_iso (e : F.restrict j ≅ G.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ F) (b : H ⟶ G),
      (restrictFunctor j).map b = (restrictFunctor j).map a ≫ e.hom ∧
      (∀ x ∈ j.opensRange, Function.Bijective (a.stalkₗ x) ∧ Function.Bijective (b.stalkₗ x)) ∧
        ∀ x, Nontrivial (H.presheaf.stalk x) →
          Nontrivial (F.presheaf.stalk x) ∨ Nontrivial (G.presheaf.stalk x) := by
  obtain ⟨H, hH, a, b, ha, hab, hsupp⟩ := exists_roof_of_restrict_hom j e.hom
  have hb : IsIso ((restrictFunctor j).map b) := by
    rw [hab]
    infer_instance
  exact ⟨H, hH, a, b, hab, fun x hx ↦ ⟨a.stalkₗ_bijective_of_isIso_restrictFunctor_map j hx,
    b.stalkₗ_bijective_of_isIso_restrictFunctor_map j hx⟩, hsupp⟩

end RestrictHom

/-- **The step of a Noetherian induction on the support.** Let `T` be a subset and `ξ` a point of a
Noetherian scheme `X`, and `P` a property that holds for the coherent modules supported in `T` whose
stalk at `ξ` is zero. If two coherent modules `M` and `N` supported in `T` are isomorphic over an
open subscheme that contains `ξ`, then they are linked by a roof `M ← H → N` with `H` coherent, such
that `P` holds for the kernels and the cokernels of both legs. -/
theorem exists_roof_kernel_cokernel_of_restrict_iso {X : Scheme.{u}} [IsNoetherian X]
    (P : X.Modules → Prop) {T : Set X} {ξ : X}
    (hsmall : ∀ (N : X.Modules) [N.IsFinitePresentation],
      {x : X | Nontrivial (N.presheaf.stalk x)} ⊆ T → Subsingleton (N.presheaf.stalk ξ) → P N)
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T)
    (hN : {x : X | Nontrivial (N.presheaf.stalk x)} ⊆ T)
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (hξ : ξ ∈ j.opensRange)
    (e : M.restrict j ≅ N.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ M) (b : H ⟶ N),
      (P (kernel a) ∧ P (cokernel a)) ∧ P (kernel b) ∧ P (cokernel b) := by
  obtain ⟨H, hfp, a, b, -, hab, hH⟩ := exists_roof_of_restrict_iso j e
  obtain ⟨ha, hb⟩ := hab ξ hξ
  have hHT : {x : X | Nontrivial (H.presheaf.stalk x)} ⊆ T := fun y hy ↦
    (hH y hy).elim (fun h ↦ hM h) fun h ↦ hN h
  exact ⟨H, hfp, a, b,
    ⟨hsmall _ ((kernel.ι a).setOf_nontrivial_stalk_subset_of_mono.trans hHT)
      (a.subsingleton_stalk_kernel_of_injective_stalkₗ ha.1),
    hsmall _ ((cokernel.π a).setOf_nontrivial_stalk_subset_of_epi.trans hM)
      (a.subsingleton_stalk_cokernel_of_surjective_stalkₗ ha.2)⟩,
    hsmall _ ((kernel.ι b).setOf_nontrivial_stalk_subset_of_mono.trans hHT)
      (b.subsingleton_stalk_kernel_of_injective_stalkₗ hb.1),
    hsmall _ ((cokernel.π b).setOf_nontrivial_stalk_subset_of_epi.trans hN)
      (b.subsingleton_stalk_cokernel_of_surjective_stalkₗ hb.2)⟩

/-- **A roof between a quasi-coherent sheaf and a free sheaf.** On a quasi-compact quasi-separated
scheme, let `M` be a quasi-coherent sheaf whose sections over an affine open `D` have a basis over
`Γ(X, D)` indexed by `Fin m`. Then `M` and the free sheaf `𝒪_X^m` receive morphisms `ψ₁ : G ⟶ M`
and `ψ₂ : G ⟶ 𝒪_X^m` from a finitely presented sheaf `G`, both bijective on stalks at every point
of `D`. -/
theorem exists_roof_free_of_basis {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (M : X.Modules) [M.IsQuasicoherent] {D : X.Opens} (hD : IsAffineOpen D) {m : ℕ}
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
