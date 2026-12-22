/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.HomGluing

/-!
# Gluing along free generators

A global section `s` of a sheaf of modules `M` on a scheme `X` is a *free generator* of `M` when
the corresponding morphism `𝒪_X ⟶ M` is an isomorphism, that is, when
`IsIso (M.unitHomEquivTop.symm s)` holds. Morphisms out of `M` are then determined by their value
on `s`, and free generators are preserved by isomorphisms and by pullback.

Let `gᵢ : Uᵢ ⟶ X` be an fpqc covering family and `M`, `N` quasi-coherent modules on `X` with free
generators `sᵢ` of `gᵢ^* M` and `tᵢ` of `gᵢ^* N`. If on every fibre product `Uᵢ ×_X Uⱼ` the
generators `sᵢ`, `sⱼ` and the generators `tᵢ`, `tⱼ` differ by the same function, then there is a
unique isomorphism `M ≅ N` carrying every `sᵢ` to `tᵢ`: line bundles with the same transition
functions are canonically isomorphic. Restrictions to the fibre products are taken by
`AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.hom_ext_of_epi_unitHomEquivTop_symm`: morphisms agreeing on
  a generator are equal.
* `AlgebraicGeometry.Scheme.Modules.isIso_unitHomEquivTop_symm_pullbackSectionsLE`,
  `AlgebraicGeometry.Scheme.Modules.isIso_unitHomEquivTop_symm_bigSectionsRestrictLE` and
  `AlgebraicGeometry.Scheme.Modules.isIso_unitHomEquivTop_symm_app`: pullbacks and restrictions of
  free generators and their images under isomorphisms are free generators.
* `TauCeti.AlgebraicGeometry.Descent.existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology` and
  `TauCeti.AlgebraicGeometry.Descent.existsUnique_iso_app_eq_of_ofArrows_mem_fpqcTopology`:
  morphisms and isomorphisms glue along local free generators with equal transition functions.

## References

* The Stacks Project, Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc
  coverings.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A free generator is a generator: the corresponding morphism `𝒪_X ⟶ M` is an epimorphism. -/
instance epi_unitHomEquivTop_symm {M : X.Modules} (s : Γ(M, ⊤))
    [IsIso (C := X.Modules) (M.unitHomEquivTop.symm s)] :
    Epi (C := X.Modules) (M.unitHomEquivTop.symm s) :=
  IsIso.epi_of_iso (C := X.Modules) _

/-- Morphisms out of a module are determined by their value on a global section `s` that generates
it, in particular on a free generator. -/
theorem hom_ext_of_epi_unitHomEquivTop_symm {M N : X.Modules} (s : Γ(M, ⊤))
    [Epi (C := X.Modules) (M.unitHomEquivTop.symm s)] {φ ψ : M ⟶ N}
    (h : φ.app ⊤ s = ψ.app ⊤ s) : φ = ψ := by
  let p : unit X ⟶ M := M.unitHomEquivTop.symm s
  have : Epi p := ‹_›
  have hp : M.unitHomEquivTop p = s := M.unitHomEquivTop.apply_symm_apply s
  refine (cancel_epi p).mp (N.unitHomEquivTop.injective ?_)
  refine (unitHomEquivTop_comp M p φ).trans (Eq.trans ?_ (unitHomEquivTop_comp M p ψ).symm)
  rw [hp, h]

/-- The pullback of a free generator is a free generator of the pullback. -/
theorem isIso_unitHomEquivTop_symm_pullbackSectionsLE (g : Y ⟶ X) {M : X.Modules} (s : Γ(M, ⊤))
    [hs : IsIso (C := X.Modules) (M.unitHomEquivTop.symm s)] :
    IsIso (C := Y.Modules)
      (((pullback g).obj M).unitHomEquivTop.symm
        (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s)) := by
  let p : unit X ⟶ M := M.unitHomEquivTop.symm s
  have : IsIso p := ‹_›
  rw [Hom.pullbackSectionsLE_top, unitHomEquivTop_symm_pullbackSections]
  exact inferInstanceAs (IsIso ((pullbackObjUnitIso g).inv ≫ (pullback g).map p))

/-- An isomorphism carries free generators to free generators. -/
theorem isIso_unitHomEquivTop_symm_app {M N : X.Modules} (φ : M ⟶ N) [IsIso φ] (s : Γ(M, ⊤))
    [hs : IsIso (C := X.Modules) (M.unitHomEquivTop.symm s)] :
    IsIso (C := X.Modules) (N.unitHomEquivTop.symm (φ.app ⊤ s)) := by
  have h : N.unitHomEquivTop.symm (φ.app ⊤ s) = M.unitHomEquivTop.symm s ≫ φ := by
    rw [Equiv.symm_apply_eq, unitHomEquivTop_comp, Equiv.apply_symm_apply]
  rw [h]
  exact IsIso.comp_isIso (C := X.Modules)

/-- The restriction of a free generator along a morphism of schemes over `X` is a free generator. -/
theorem isIso_unitHomEquivTop_symm_bigSectionsRestrictLE {U : Scheme.{u}} {h : U ⟶ X} {q : Y ⟶ X}
    {M : X.Modules} (b : Y ⟶ U) (w : b ≫ h = q) (s : Γ((pullback h).obj M, ⊤))
    [hs : IsIso (C := U.Modules) (((pullback h).obj M).unitHomEquivTop.symm s)] :
    IsIso (C := Y.Modules) (((pullback q).obj M).unitHomEquivTop.symm
      (bigSectionsRestrictLE M b w ⊤ ⊤ b.preimage_top.ge s)) := by
  rw [bigSectionsRestrictLE_apply]
  exact isIso_unitHomEquivTop_symm_app
    ((pullbackComp b h).hom.app M ≫ (pullbackCongr w).hom.app M) _
    (hs := isIso_unitHomEquivTop_symm_pullbackSectionsLE b s)

/-- The global section `1` generates the structure sheaf freely. -/
instance isIso_unitHomEquivTop_symm_one :
    IsIso (C := X.Modules) ((𝟙_ X.Modules).unitHomEquivTop.symm (1 : Γ(X, ⊤))) := by
  have h : (𝟙_ X.Modules).unitHomEquivTop.symm (1 : Γ(X, ⊤)) = 𝟙 (unit X) := by
    refine ((𝟙_ X.Modules).unitHomEquivTop.symm_apply_eq).mpr ?_
    exact (unitHomEquivTop_apply (𝟙_ X.Modules) (𝟙 (unit X))).symm
  rw [h]
  exact IsIso.id (C := X.Modules) _

open TauCeti.AlgebraicGeometry.Descent in
/-- Restricting along `a` the value of `ψ : g^* M ⟶ g^* N` on the pullback of a global section `s`
of `M` gives the value on the pullback of `s` of the restriction of `ψ` along `a`. -/
theorem bigSectionsRestrictLE_app_pullbackSectionsLE {U : Scheme.{u}} {g : U ⟶ X} {q : Y ⟶ X}
    {M N : X.Modules} (ψ : (pullback g).obj M ⟶ (pullback g).obj N) (a : Y ⟶ U) (h : a ≫ g = q)
    (s : Γ(M, ⊤)) :
    bigSectionsRestrictLE N a h ⊤ ⊤ a.preimage_top.ge
        (ψ.app ⊤ (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s)) =
      (modulesPullHom ψ a q q h h).app ⊤ (q.pullbackSectionsLE M ⊤ ⊤ q.preimage_top.ge s) := by
  rw [bigSectionsRestrictLE_app a h h ψ ⊤ ⊤ a.preimage_top.ge,
    bigSectionsRestrictLE_pullbackSectionsLE]

/-- Around a commutative square, the comparison `a^* g^* M ≅ b^* h^* M` carries the pullback of `s`
to `r` times the pullback of `t` when the restrictions of `s` and `t` along `a` and `b` differ by
the factor `r`. -/
theorem pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE_eq_smul {U V : Scheme.{u}} {g : U ⟶ X}
    {h : V ⟶ X} {a : Y ⟶ U} {b : Y ⟶ V} (w : a ≫ g = b ≫ h) (M : X.Modules)
    (s : Γ((pullback g).obj M, ⊤)) (t : Γ((pullback h).obj M, ⊤)) (r : Γ(Y, ⊤))
    (hr : bigSectionsRestrictLE M a w ⊤ ⊤ a.preimage_top.ge s =
      r • bigSectionsRestrictLE M b rfl ⊤ ⊤ b.preimage_top.ge t) :
    ((pullbackCompIsoOfCommSq ⟨w⟩).hom.app M).app ⊤
        (a.pullbackSectionsLE _ ⊤ ⊤ a.preimage_top.ge s) =
      r • b.pullbackSectionsLE _ ⊤ ⊤ b.preimage_top.ge t := by
  rw [pullbackCompIsoOfCommSq_hom_app, ← Category.assoc, Hom.comp_app,
    ConcreteCategory.comp_apply, ← bigSectionsRestrictLE_apply, hr, Hom.app_smul,
    pullbackComp_inv_app_bigSectionsRestrictLE]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.Descent

open Scheme.Modules

/-- **Morphisms glue along free generators.** Let `gᵢ : Uᵢ ⟶ X` be an fpqc covering family, let
`sᵢ` be free generators of `gᵢ^* M` and `tᵢ` global sections of `gᵢ^* N`. If on every fibre product
`Uᵢ ×_X Uⱼ` there is a function `r` with `sᵢ = r sⱼ` and `tᵢ = r tⱼ`, there is a unique morphism
`M ⟶ N` whose pullbacks carry `sᵢ` to `tᵢ`. -/
theorem existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type v} {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
    (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)
    (s : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj M, ⊤))
    (t : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj N, ⊤))
    (hs : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)))
    (h : ∀ i j, ∃ r : Γ(pullback (g i) (g j), ⊤),
      bigSectionsRestrictLE M (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s i) =
        r • bigSectionsRestrictLE M (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s j) ∧
      bigSectionsRestrictLE N (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t i) =
        r • bigSectionsRestrictLE N (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t j)) :
    ∃! θ : M ⟶ N, ∀ i, ((Scheme.Modules.pullback (g i)).map θ).app ⊤ (s i) = t i := by
  let φ (i : ι) : (Scheme.Modules.pullback (g i)).obj M ⟶ (Scheme.Modules.pullback (g i)).obj N :=
    inv (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)) ≫
      Equiv.symm (unitHomEquivTop _) (t i)
  have hφ (i : ι) : (φ i).app ⊤ (s i) = t i := by
    have := hs i
    have h := unitHomEquivTop_comp _ (Equiv.symm (unitHomEquivTop _) (s i)) (φ i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, ← Equiv.eq_symm_apply]
    exact IsIso.hom_inv_id_assoc (C := (U i).Modules) _ _
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology (M := M)
    (N := N) g hg φ fun i j ↦ by
      have := hs i
      have := isIso_unitHomEquivTop_symm_pullbackSectionsLE (pullback.fst (g i) (g j)) (s i)
      refine hom_ext_of_epi_unitHomEquivTop_symm
        ((pullback.fst (g i) (g j)).pullbackSectionsLE _ ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s i)) ?_
      obtain ⟨r, hr, hr'⟩ := h i j
      have hs' := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE_eq_smul
        pullback.condition M (s i) (s j) r hr
      have ht' := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE_eq_smul
        pullback.condition N (t i) (t j) r hr'
      rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        hs', Hom.app_smul, Scheme.Hom.pullbackSectionsLE_naturality,
        Scheme.Hom.pullbackSectionsLE_naturality, hφ, hφ, ht']
  refine ⟨θ, fun i ↦ by rw [hθ, hφ], fun θ' hθ' ↦ huniq θ' fun i ↦ ?_⟩
  exact hom_ext_of_epi_unitHomEquivTop_symm (s i) ((hθ' i).trans (hφ i).symm)

/-- **Isomorphisms glue along free generators.** Let `gᵢ : Uᵢ ⟶ X` be an fpqc covering family, and
let `sᵢ` and `tᵢ` be free generators of `gᵢ^* M` and `gᵢ^* N`. If on every fibre product
`Uᵢ ×_X Uⱼ` there is a function `r` with `sᵢ = r sⱼ` and `tᵢ = r tⱼ`, there is a unique isomorphism
`M ≅ N` whose pullbacks carry `sᵢ` to `tᵢ`. -/
theorem existsUnique_iso_app_eq_of_ofArrows_mem_fpqcTopology {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type v} {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
    (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)
    (s : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj M, ⊤))
    (t : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj N, ⊤))
    (hs : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (s i)))
    (ht : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (t i)))
    (h : ∀ i j, ∃ r : Γ(pullback (g i) (g j), ⊤),
      bigSectionsRestrictLE M (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s i) =
        r • bigSectionsRestrictLE M (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (s j) ∧
      bigSectionsRestrictLE N (pullback.fst (g i) (g j)) pullback.condition ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t i) =
        r • bigSectionsRestrictLE N (pullback.snd (g i) (g j)) rfl ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge (t j)) :
    ∃! θ : M ≅ N, ∀ i, ((Scheme.Modules.pullback (g i)).map θ.hom).app ⊤ (s i) = t i := by
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology g hg s t hs h
  obtain ⟨θ', hθ', -⟩ := existsUnique_hom_app_eq_of_ofArrows_mem_fpqcTopology g hg t s ht
    fun i j ↦ (h i j).imp fun _ hr ↦ hr.symm
  -- An endomorphism fixing all the generators is the identity.
  have hid {L : X.Modules} [L.IsQuasicoherent]
      (x : ∀ i, Γ((Scheme.Modules.pullback (g i)).obj L, ⊤))
      (hx : ∀ i, IsIso (C := (U i).Modules) (Equiv.symm (unitHomEquivTop _) (x i))) (χ : L ⟶ L)
      (hχ : ∀ i, ((Scheme.Modules.pullback (g i)).map χ).app ⊤ (x i) = x i) : χ = 𝟙 L :=
    pullback_hom_ext_of_mem_fpqcTopology (M := ⟨L, inferInstance⟩) (N := ⟨L, inferInstance⟩) g hg
      fun i ↦ hom_ext_of_epi_unitHomEquivTop_symm (x i) (by simp [hχ i])
  refine ⟨⟨θ, θ', hid s hs _ fun i ↦ ?_, hid t ht _ fun i ↦ ?_⟩, hθ,
    fun χ hχ ↦ Iso.ext (huniq _ hχ)⟩
  · rw [Functor.map_comp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hθ, hθ']
  · rw [Functor.map_comp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hθ', hθ]

end TauCeti.AlgebraicGeometry.Descent
