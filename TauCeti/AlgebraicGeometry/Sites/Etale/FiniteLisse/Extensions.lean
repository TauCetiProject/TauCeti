/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Kernels
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Products
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Grothendieck

/-!
# Extensions of finite lisse étale sheaves

Over a Noetherian coefficient ring `Λ`, an extension of finite lisse étale sheaves of `Λ`-modules
is finite lisse (`CategoryTheory.Sheaf.isClosedUnderExtensions_isFiniteLisse`), on every scheme
and with no invertibility hypothesis. Unlike kernels and cokernels, an extension of constant
sheaves need not be split, even locally: the constant sheaf `ℤ/ℓ²` is a non-split extension of
`ℤ/ℓ` by `ℤ/ℓ`, via `0 → ℤ/ℓ → ℤ/ℓ² → ℤ/ℓ → 0` with first map multiplication by `ℓ`. The proof
instead presents the middle term locally as a cokernel of finite lisse sheaves.

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be short exact, with `X₁` finite lisse and `X₃` the constant sheaf on
a finitely generated module `M`, after passing to an étale cover. Choose a surjection
`π : Λⁿ ⟶ M`. Morphisms out of constant sheaves on finite free modules lift étale locally along
epimorphisms (`CategoryTheory.Sheaf.exists_mem_comp_smallEtalePullback_map_eq`): the images of
the basis vectors are sections, which lift locally, and a constant sheaf on a free module on a
site with a terminal object is free on its global sections. So, étale locally, the constant
morphism `Λⁿ ⟶ M` lifts to some `a : Λⁿ ⟶ X₂`. Then `X₂` is the cokernel of a morphism from the
kernel of `Λⁿ ⟶ X₃` to `Λⁿ ⊞ X₁`
(`CategoryTheory.ObjectProperty.prop_X₂_of_shortExact_of_epi_comp`), so it is finite lisse by
the closure of finite lisse sheaves under kernels (this uses that `Λ` is Noetherian), cokernels
and finite products. Since being finite lisse is étale local, this proves the claim.

## Main declarations

* `CategoryTheory.Sheaf.exists_mem_comp_smallEtalePullback_map_eq`: morphisms out of the
  constant sheaf on a finite free module lift étale locally along epimorphisms.
* `CategoryTheory.Sheaf.isClosedUnderExtensions_isFiniteLisse`: finite lisse sheaves are closed
  under extensions.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.
* The Stacks Project, Section 59.64, Locally constant sheaves, and Lemma 59.71.6, Tag 03RZ.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace CategoryTheory.Sheaf

variable {U : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- Naturality of the unit of the inverse image along an étale `W ⟶ U`, evaluated on a section
`t` over `W` of `F` whose image under `p` is the restriction of a section `s` of `G` over `U`. -/
private theorem smallEtalePullback_map_app_unit_map
    {F G : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)} (p : F ⟶ G) {W : U.Etale}
    (f : W ⟶ Etale.mk (𝟙 U)) {s : G.obj.obj (op (Etale.mk (𝟙 U)))} {t : F.obj.obj (op W)}
    (ht : p.hom.app (op W) t = G.obj.map f.op s)
    (d : Etale.mk (𝟙 W.left) ⟶ (Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).obj W)
    (e : Etale.mk (𝟙 W.left) ⟶
      (Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).obj (Etale.mk (𝟙 U))) :
    ((W.hom.smallEtalePullback (ModuleCat.{u} Λ)).map p).hom.app (op (Etale.mk (𝟙 W.left)))
        (((W.hom.smallEtalePullback (ModuleCat.{u} Λ)).obj F).obj.map d.op
          (((W.hom.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F).hom.app (op W) t)) =
      ((W.hom.smallEtalePullback (ModuleCat.{u} Λ)).obj G).obj.map e.op
        (((W.hom.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app G).hom.app
          (op (Etale.mk (𝟙 U))) s) := by
  let adj := W.hom.smallEtaleAdjunction (ModuleCat.{u} Λ)
  have huT : IsTerminal
      ((Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).obj (Etale.mk (𝟙 U))) :=
    (Etale.mkIdTerminal U).isTerminalObj _
  have h₁ := NatTrans.naturality_apply ((W.hom.smallEtalePullback (ModuleCat.{u} Λ)).map p).hom
    d.op ((adj.unit.app F).hom.app (op W) t)
  have h₂ := congr_arg (fun φ ↦ φ.hom.app (op W) t) (adj.unit.naturality p)
  have h₃ := NatTrans.naturality_apply (adj.unit.app G).hom f.op s
  simp only [Functor.id_map, Functor.id_obj, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ht] at h₂ h₃
  have h₄ : ((W.hom.smallEtalePullback (ModuleCat.{u} Λ)).map p).hom.app
      (op ((Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).obj W))
        ((adj.unit.app F).hom.app (op W) t) =
      ((W.hom.smallEtalePullback (ModuleCat.{u} Λ)).obj G).obj.map
        ((Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).map f).op
          ((adj.unit.app G).hom.app (op (Etale.mk (𝟙 U))) s) :=
    h₂.symm.trans h₃
  refine h₁.trans ?_
  rw [h₄, ← huT.hom_ext (d ≫ (Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).map f) e]
  simp only [op_comp, Functor.map_comp]
  -- `rw` and `simp` cannot use `ConcreteCategory.comp_apply` here: at instance transparency the
  -- goal does not typecheck (`Etale` is seen both as a predicate and as a `MorphismProperty`).
  exact (ConcreteCategory.comp_apply _ _ _).symm

/-- **Morphisms out of constant sheaves on finite free modules lift étale locally.** Let
`p : F ⟶ G` be an epimorphism of étale sheaves of `Λ`-modules on `U`, and `σ` a morphism to `G`
from the constant sheaf on a finite free `Λ`-module `L`. Every étale `U`-scheme `W` in some
covering sieve of `U` admits a lift of the inverse image of `σ` along `W ⟶ U` through the inverse
image of `p`. -/
theorem exists_mem_comp_smallEtalePullback_map_eq
    {F G : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)} (p : F ⟶ G) [Epi p]
    {L : ModuleCat.{u} Λ} [Module.Free Λ L] [Module.Finite Λ L]
    (σ : (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).obj L ⟶ G) :
    ∃ R ∈ smallEtaleTopology U (Etale.mk (𝟙 U)), ∀ ⦃W : U.Etale⦄ (f : W ⟶ Etale.mk (𝟙 U)), R f →
      ∃ a : (constantSheaf (smallEtaleTopology W.left) (ModuleCat.{u} Λ)).obj L ⟶
          (W.hom.smallEtalePullback (ModuleCat.{u} Λ)).obj F,
        a ≫ (W.hom.smallEtalePullback (ModuleCat.{u} Λ)).map p =
          (W.hom.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) L).inv ≫
            (W.hom.smallEtalePullback (ModuleCat.{u} Λ)).map σ := by
  have hT := Etale.mkIdTerminal U
  have : Sheaf.IsLocallySurjective p :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := p)).2 inferInstance
  let b := Module.Free.chooseBasis Λ L
  let g (i : Module.Free.ChooseBasisIndex Λ L) : G.obj.obj (op (Etale.mk (𝟙 U))) :=
    ((constantSheafAdj _ _ hT).homEquiv _ _ σ).hom (b i)
  refine ⟨Finset.univ.inf fun i ↦ Presheaf.imageSieve p.hom (g i),
    (smallEtaleTopology U).finset_inf_mem fun i _ ↦ Presheaf.imageSieve_mem _ p.hom (g i),
    fun W f hf ↦ ?_⟩
  have ht (i) : ∃ t, p.hom.app (op W) t = G.obj.map f.op (g i) :=
    Finset.inf_le (f := fun i ↦ Presheaf.imageSieve p.hom (g i)) (Finset.mem_univ i) f hf
  choose t ht using ht
  let adj := W.hom.smallEtaleAdjunction (ModuleCat.{u} Λ)
  have hT' := Etale.mkIdTerminal W.left
  have huT : IsTerminal
      ((Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom).obj (Etale.mk (𝟙 U))) :=
    hT.isTerminalObj _
  -- The diagonal of `W ⟶ U`, as a point of the base change of `W` over `W`.
  let d : Etale.mk (𝟙 W.left) ⟶ W.hom.smallEtaleBaseChange.obj W :=
    W.hom.smallEtaleMapBaseChangeAdj.unit.app _ ≫
      W.hom.smallEtaleBaseChange.map W.hom.smallEtaleMapObjIdIso.hom
  -- Sections over `W` give global sections of the inverse image along `W ⟶ U`.
  let τ (H : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) :
      H.obj.obj (op W) ⟶ ((W.hom.smallEtalePullback _).obj H).obj.obj (op (Etale.mk (𝟙 W.left))) :=
    (adj.unit.app H).hom.app (op W) ≫ ((W.hom.smallEtalePullback _).obj H).obj.map d.op
  refine ⟨((constantSheafAdj _ _ hT').homEquiv _ _).symm
    (ModuleCat.ofHom (b.constr ℕ fun i ↦ τ F (t i))), ?_⟩
  apply ((constantSheafAdj _ _ hT').homEquiv _ _).injective
  have key : (constantSheafAdj (smallEtaleTopology W.left) _ huT).homEquiv _ _
      ((W.hom.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) L).inv ≫
        (W.hom.smallEtalePullback _).map σ) =
      (constantSheafAdj _ _ hT).homEquiv _ _ σ ≫ (adj.unit.app G).hom.app (op (Etale.mk (𝟙 U))) :=
    Functor.constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map
      (Hom.smallEtaleBaseChange (X := W.left) (Y := U) W.hom) _ hT huT σ
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    ← constantSheafAdj_homEquiv_comp_map _ hT' huT (huT.from _), key]
  ext : 1
  refine b.ext fun i ↦ ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Module.Basis.constr_basis]
  exact smallEtalePullback_map_app_unit_map p f (ht i) d (huT.from _)

/-- An extension of the constant sheaf on a finitely generated module by a finite lisse sheaf is
finite lisse, over a Noetherian coefficient ring. -/
private theorem isFiniteLisse_X₂_of_iso_constantSheaf [IsNoetherianRing Λ]
    {S : ShortComplex (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))} (hS : S.ShortExact)
    (h₁ : S.X₁.IsFiniteLisse) {M : ModuleCat.{u} Λ} [Module.Finite Λ M]
    (e : S.X₃ ≅ (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).obj M) :
    S.X₂.IsFiniteLisse := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  let q := (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).map
    (ModuleCat.ofHom (X := ModuleCat.of Λ (Fin n → Λ)) π) ≫ e.inv
  have : Epi (ModuleCat.ofHom (X := ModuleCat.of Λ (Fin n → Λ)) π) :=
    (ModuleCat.epi_iff_surjective _).2 hπ
  have : (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).IsLeftAdjoint :=
    (constantSheafAdj _ _ (Etale.mkIdTerminal U)).isLeftAdjoint
  have : Epi q := by
    dsimp only [q]
    infer_instance
  have := hS.epi_g
  obtain ⟨R, hR, hlift⟩ := exists_mem_comp_smallEtalePullback_map_eq S.g q
  refine (S.X₂.isLocallyConstantIn_smallEtaleTopology_iff_of_mem _ hR).2 fun W f hf ↦ ?_
  obtain ⟨a, ha⟩ := hlift f hf
  have : Epi (a ≫ (S.map (W.hom.smallEtalePullback (ModuleCat.{u} Λ))).g) := by
    rw [ShortComplex.map_g, ha]
    infer_instance
  exact ObjectProperty.prop_X₂_of_shortExact_of_epi_comp
    (IsFiniteLisse : ObjectProperty (Sheaf (smallEtaleTopology W.left) (ModuleCat.{u} Λ)))
    (Hom.shortExact_map_smallEtalePullback W.hom hS) a (isFiniteLisse_constantSheaf _)
    (h₁.smallEtalePullback W.hom)
    (((isFiniteLisse_constantSheaf M).of_iso e.symm).smallEtalePullback W.hom)

/-- **Extensions of finite lisse sheaves.** Over a Noetherian coefficient ring, finite lisse étale
sheaves of `Λ`-modules are closed under extensions. -/
instance isClosedUnderExtensions_isFiniteLisse [IsNoetherianRing Λ] :
    ObjectProperty.IsClosedUnderExtensions
      (IsFiniteLisse : ObjectProperty (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    refine (S.X₂.isLocallyConstantIn_smallEtaleTopology_iff_of_mem _
      ((S.X₃.isLocallyConstantIn_iff_of_isTerminal _ (Etale.mkIdTerminal U)).1 h₃)).2
        fun W f hf ↦ ?_
    obtain ⟨M, hM, ⟨e⟩⟩ := (S.X₃.locallyConstantSieve_smallEtaleTopology_iff _ f).1 hf
    have := (ModuleCat.isFG_iff M).1 hM
    exact isFiniteLisse_X₂_of_iso_constantSheaf (Hom.shortExact_map_smallEtalePullback W.hom hS)
      (h₁.smallEtalePullback W.hom) e

end CategoryTheory.Sheaf
