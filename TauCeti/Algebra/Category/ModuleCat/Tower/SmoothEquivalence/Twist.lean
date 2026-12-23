/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Twisting smooth modules and discrete modules over the completion

Let `A` be a ring, `J₀ ⊇ J₁ ⊇ ⋯` a decreasing family of left ideals with the right-shift estimate,
and `Â = lim A ⧸ Jₙ` the completion (`TauCeti.ModuleTower.limRing`), with the canonical ring
homomorphism `ι : A → Â` (`TauCeti.ModuleTower.toLimRingHom`). Smooth `A`-modules are the same as
discrete `Â`-modules (`TauCeti.ModuleTower.smoothModulesEquivalence`).

Restriction of scalars commutes with this equivalence. Let `B` be another ring with such a family
of left ideals, and let `f : B → A` and `g : B̂ → Â` be ring homomorphisms with `g ∘ ι = ι ∘ f` and
`g` continuous. Then restricting smooth modules along `f` corresponds to restricting discrete
modules along `g`, in both directions, by isomorphisms with identity components
(`TauCeti.ModuleTower.smoothModulesToDiscreteRestrictScalarsIso`,
`TauCeti.ModuleTower.discreteModulesToSmoothRestrictScalarsIso`).

Let a monoid `H` act on `A` and on `Â` by ring automorphisms `a h` and `b h`, compatibly with `ι`,
`b h ∘ ι = ι ∘ a h`, such that each `(b h)⁻¹` is continuous. Twisting modules by these actions
(`MonoidHom.restrictScalarsMonoidalLeftAction`) gives coherent actions of `H` on the discrete
`Â`-modules and on the smooth `A`-modules. For the latter, each `(a h)⁻¹` must carry some `Jₘ`
into each `Jₙ`; this follows from the continuity of `(b h)⁻¹`
(`TauCeti.ModuleTower.exists_le_comap_of_continuous`), as the topology of `Â` induces the
`J`-adic topology on `A`.

This file proves that the equivalence `smoothModulesEquivalence` is equivariant for these two
actions, in both directions, with lineators the identity maps of the underlying abelian groups
(`TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete`,
`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth`). Restriction along `ι` is equivariant
because `ι` intertwines the two actions. Extension to `Â` is equivariant because the action of `Â`
on a twisted smooth module is the action on the module precomposed with `(b h)⁻¹`
(`TauCeti.ModuleTower.limSmul_restrictScalars`): both are locally constant extensions of the same
action of `A`, and such an extension is unique.

So a categorical action on discrete modules over the completion can be computed on smooth modules
over `A`, and conversely.

## Main results

* `TauCeti.ModuleTower.smoothModulesToDiscreteRestrictScalarsIso`,
  `TauCeti.ModuleTower.discreteModulesToSmoothRestrictScalarsIso`: the two functors of
  `TauCeti.ModuleTower.smoothModulesEquivalence` commute with restriction of scalars.
* `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete`,
  `TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth`: the two functors of
  `TauCeti.ModuleTower.smoothModulesEquivalence` are equivariant for the twisting actions, with
  identity lineators.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.4–1.3.5 and §2.1.2, for the
  twisting action of a group of automorphisms on smooth modules and the identification of smooth
  modules with discrete modules over the completion.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

universe u w

variable {A : Type u} [Ring A] {J : ℕ → Submodule A A} {hJ : Antitone J}

/-! ### Restriction of scalars along one ring homomorphism -/

section RestrictScalars

variable {B : Type*} [Ring B] {I : ℕ → Submodule B B} {hI : Antitone I}

/-- If a ring homomorphism `f : B →+* A` extends to a continuous map `g` of the completions, then
`f` pulls each `Jₙ` back to a superset of some `Iₘ`. So restriction of scalars along `f` preserves
smooth modules (`TauCeti.smoothModules_restrictScalars`). -/
theorem exists_le_comap_of_continuous {f : B →+* A}
    {g : (quotients I hI).lim → (quotients J hJ).lim} (hg : Continuous g)
    (hfg : ∀ x, g (toLimQuotients I hI x) = toLimQuotients J hJ (f x)) (n : ℕ) :
    ∃ m, I m ≤ Ideal.comap f (J n) :=
  exists_forall_mem_of_continuous (φ := f) (map_zero f) hg hfg n

variable (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  (hIr : ∀ (b : B) (n : ℕ), ∃ m, ∀ c ∈ I m, c * b ∈ I n) (f : B →+* A)
  (g : letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    (quotients I hI).lim →+* (quotients J hJ).lim)
  (hg : letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr; Continuous g)
  (hfg : letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    ∀ x, g (toLimQuotients I hI x) = toLimQuotients J hJ (f x))

/-- **Restriction of scalars commutes with extension to the completion.** Let `f : B → A` be a ring
homomorphism and `g : lim B ⧸ Iₙ → lim A ⧸ Jₙ` a continuous ring homomorphism with `g ∘ ι = ι ∘ f`.
Extending to the completion of `B` the restriction along `f` of a smooth `A`-module is restricting
its extension along `g`. The components are identity maps
(`TauCeti.ModuleTower.smoothModulesToDiscreteRestrictScalarsIso_hom_app_hom_apply`). -/
def smoothModulesToDiscreteRestrictScalarsIso :
    letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    smoothModulesRestrictScalars.{w} f (exists_le_comap_of_continuous hg hfg) ⋙
        smoothModulesToDiscrete hIr ≅
      smoothModulesToDiscrete hJr ⋙ discreteModulesRestrictScalars hg :=
  letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
  -- Both functors keep the underlying abelian groups and maps, so the components are identity maps;
  -- the explicit instances name the two module structures compared.
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ <| LinearEquiv.toModuleIso <|
      @AddEquiv.toLinearEquiv _ _ _ _ _ _
        ((smoothModulesToDiscrete hIr).obj ((smoothModulesRestrictScalars f
          (exists_le_comap_of_continuous hg hfg)).obj M)).obj.isModule
        ((discreteModulesRestrictScalars hg).obj ((smoothModulesToDiscrete hJr).obj M)).obj.isModule
        (AddEquiv.refl M.obj) fun x m ↦
          -- `x` acts on the restricted module as `g x` acts on the extension of `M`.
          (smoothModulesToDiscrete_obj_smul hIr _ x m).trans <|
            (limSmul_restrictScalars hg hfg M.property _ x m).trans <|
              (smoothModulesToDiscrete_obj_smul hJr M (g x) m).symm.trans
                (ModuleCat.restrictScalars.smul_def
                  (M := ((smoothModulesToDiscrete hJr).obj M).obj) g x m).symm)
    fun _ ↦ rfl

/-- **Restriction of scalars commutes with restriction from the completion.** Let `f : B → A` be a
ring homomorphism and `g : lim B ⧸ Iₙ → lim A ⧸ Jₙ` a continuous ring homomorphism with
`g ∘ ι = ι ∘ f`. Restricting to `B` the restriction along `g` of a discrete module over the
completion of `A` is restricting along `f` its restriction to `A`. The components are identity maps
(`TauCeti.ModuleTower.discreteModulesToSmoothRestrictScalarsIso_hom_app_hom_apply`). -/
def discreteModulesToSmoothRestrictScalarsIso :
    letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    discreteModulesRestrictScalars.{w} hg ⋙ discreteModulesToSmooth hIr ≅
      discreteModulesToSmooth hJr ⋙
        smoothModulesRestrictScalars f (exists_le_comap_of_continuous hg hfg) :=
  letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
  -- As above, the components are identity maps between the two module structures named.
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ <| LinearEquiv.toModuleIso <|
      @AddEquiv.toLinearEquiv _ _ _ _ _ _
        ((discreteModulesToSmooth hIr).obj ((discreteModulesRestrictScalars hg).obj M)).obj.isModule
        ((smoothModulesRestrictScalars f (exists_le_comap_of_continuous hg hfg)).obj
          ((discreteModulesToSmooth hJr).obj M)).obj.isModule
        (AddEquiv.refl M.obj) fun b m ↦
          -- `b` acts on both sides as `g (ι b) = ι (f b)` acts on `M`.
          (discreteModulesToSmooth_obj_smul hIr _ b m).trans <|
            (ModuleCat.restrictScalars.smul_def (M := M.obj) g _ m).trans <|
              (congrArg (· • (show M.obj from m)) (hfg b)).trans <|
                (discreteModulesToSmooth_obj_smul hJr M (f b) m).symm.trans
                  (ModuleCat.restrictScalars.smul_def
                    (M := ((discreteModulesToSmooth hJr).obj M).obj) f b m).symm)
    fun _ ↦ rfl

/-- The comparison of restriction of scalars with extension to the completion is the identity on
the underlying abelian group. -/
@[simp]
theorem smoothModulesToDiscreteRestrictScalarsIso_hom_app_hom_apply
    (M : (smoothModules.{w} J).FullSubcategory)
    (m : ((smoothModulesToDiscrete (hJ := hI) hIr).obj ((smoothModulesRestrictScalars f
      (exists_le_comap_of_continuous hg hfg)).obj M)).obj) :
    letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    dsimp% ((smoothModulesToDiscreteRestrictScalarsIso hJr hIr f g hg hfg).hom.app M).hom m =
      show M.obj from m :=
  (rfl)

/-- The inverse of the comparison of restriction of scalars with extension to the completion is
the identity on the underlying abelian group. -/
@[simp]
theorem smoothModulesToDiscreteRestrictScalarsIso_inv_app_hom_apply :
    letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    ∀ (M : (smoothModules.{w} J).FullSubcategory)
      (m : ((discreteModulesRestrictScalars hg).obj ((smoothModulesToDiscrete hJr).obj M)).obj),
      dsimp% ((smoothModulesToDiscreteRestrictScalarsIso hJr hIr f g hg hfg).inv.app M).hom m =
        show M.obj from m :=
  fun _ _ ↦ (rfl)

/-- The comparison of restriction of scalars with restriction from the completion is the identity
on the underlying abelian group. -/
@[simp]
theorem discreteModulesToSmoothRestrictScalarsIso_hom_app_hom_apply :
    letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    ∀ (M : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
      (m : ((discreteModulesToSmooth hIr).obj ((discreteModulesRestrictScalars hg).obj M)).obj),
      dsimp% ((discreteModulesToSmoothRestrictScalarsIso hJr hIr f g hg hfg).hom.app M).hom m =
        show M.obj from m :=
  fun _ _ ↦ (rfl)

/-- The inverse of the comparison of restriction of scalars with restriction from the completion
is the identity on the underlying abelian group. -/
@[simp]
theorem discreteModulesToSmoothRestrictScalarsIso_inv_app_hom_apply :
    letI := limRing (hJ := hJ) hJr; letI := limRing (hJ := hI) hIr
    ∀ (M : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
      (m : ((smoothModulesRestrictScalars f (exists_le_comap_of_continuous hg hfg)).obj
        ((discreteModulesToSmooth hJr).obj M)).obj),
      dsimp% ((discreteModulesToSmoothRestrictScalarsIso hJr hIr f g hg hfg).inv.app M).hom m =
        show M.obj from m :=
  fun _ _ ↦ (rfl)

end RestrictScalars

/-! ### The twisting actions of a monoid -/

section Twist

variable (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  {H : Type*} [Monoid H] (a : H →* RingAut A)

variable (b : letI := limRing (hJ := hJ) hJr; H →* RingAut (quotients J hJ).lim)
  (hab : letI := limRing (hJ := hJ) hJr
    ∀ h x, b h (toLimQuotients J hJ x) = toLimQuotients J hJ (a h x))
  (hb : letI := limRing (hJ := hJ) hJr; ∀ h, Continuous (b h).symm)

include hab in
/-- The inverses of compatible automorphisms are compatible. -/
private theorem symm_toLimQuotients (h : H) (x : A) :
    letI := limRing (hJ := hJ) hJr
    (b h).symm (toLimQuotients J hJ x) = toLimQuotients J hJ ((a h).symm x) := by
  let := limRing (hJ := hJ) hJr
  rw [RingEquiv.symm_apply_eq, hab, RingEquiv.apply_symm_apply]

include hab in
/-- The canonical ring homomorphism `ι` intertwines `a` and `b`. -/
private theorem toLimRingHom_compat (h : H) (x : A) :
    letI := limRing (hJ := hJ) hJr
    toLimRingHom hJr (a h x) = b h (toLimRingHom hJr x) := by
  rw [coe_toLimRingHom, hab]

include hab hb in
/-- If ring automorphisms `a h` of `A` and `b h` of the completion are compatible with `ι`, and
each `(b h)⁻¹` is continuous, then `(a h)⁻¹` pulls each `Jₙ` back to a superset of some `Jₘ`. So
the twists by `a` preserve smooth modules (`MonoidHom.isStableUnderLeftAction_smoothModules`). -/
theorem exists_le_comap_symm (h : H) (n : ℕ) : ∃ m, J m ≤ Ideal.comap (a h).symm (J n) :=
  exists_le_comap_of_continuous (f := ((a h).symm : A →+* A)) (hb h)
    (symm_toLimQuotients hJr a b hab h) n

/-- **Restriction to `A` of discrete modules over the completion is equivariant** for the twisting
actions of `H` through `b` and through `a`: both twists of a module `M` are restriction of scalars
along `ι ∘ (a h)⁻¹ = (b h)⁻¹ ∘ ι`, and the lineators are identity maps of `M`. -/
@[instance_reducible]
def leftLinearDiscreteModulesToSmooth :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (discreteModulesToSmooth (hJ := hJ) hJr).LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := b.restrictScalarsMonoidalLeftAction.{w}
  letI := b.isStableUnderLeftAction_discreteModules.{w} hb
  letI := a.isStableUnderLeftAction_smoothModules.{w} J (exists_le_comap_symm hJr a b hab hb)
  letI := (toLimRingHom hJr).leftLinearRestrictScalars.{w} (a := a) (b := b)
    (toLimRingHom_compat hJr a b hab)
  inferInstanceAs (((smoothModules J).lift
    ((discreteModules _).ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr)) _).LeftLinear
      (Discrete H))

/-- The lax lineators of `TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth` are identity
maps. -/
lemma leftLinearDiscreteModulesToSmooth_μₗ_hom_apply (c : Discrete H)
    (M : letI := limRing (hJ := hJ) hJr; (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
    (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearDiscreteModulesToSmooth hJr a b hab hb
    (μₗ (discreteModulesToSmooth (hJ := hJ) hJr) c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  -- By definition the functor is `lift` of `ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr)`,
  -- whose lineators are those of `RingHom.leftLinearRestrictScalars`.
  (toLimRingHom hJr).leftLinearRestrictScalars_μₗ_apply (a := a) (b := b)
    (toLimRingHom_compat hJr a b hab) c M.obj x

/-- The oplax lineators of `TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth` are identity
maps. -/
lemma leftLinearDiscreteModulesToSmooth_δₗ_hom_apply (c : Discrete H)
    (M : letI := limRing (hJ := hJ) hJr; (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
    (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearDiscreteModulesToSmooth hJr a b hab hb
    (δₗ (discreteModulesToSmooth (hJ := hJ) hJr) c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  -- By definition the functor is `lift` of `ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr)`,
  -- whose lineators are those of `RingHom.leftLinearRestrictScalars`.
  (toLimRingHom hJr).leftLinearRestrictScalars_δₗ_apply (a := a) (b := b)
    (toLimRingHom_compat hJr a b hab) c M.obj x

/-- The lax lineator of extension to the completion: the identity map of the underlying module,
from the twist of the extension of a smooth module to the extension of its twist. -/
private def smoothModulesToDiscreteμ (c : Discrete H) (M : (smoothModules.{w} J).FullSubcategory) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    c ⊙ₗ (smoothModulesToDiscrete hJr).obj M ⟶ (smoothModulesToDiscrete hJr).obj (c ⊙ₗ M) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  -- By definition, `c` acts on both categories by restriction of scalars.
  (smoothModulesToDiscreteRestrictScalarsIso hJr hJr ((a c.as).symm : A →+* A)
    ((b c.as).symm : (quotients J hJ).lim →+* (quotients J hJ).lim) (hb c.as)
    (symm_toLimQuotients hJr a b hab c.as)).inv.app M

/-- The oplax lineator of extension to the completion: the identity map of the underlying module,
from the extension of the twist of a smooth module to the twist of its extension. -/
private def smoothModulesToDiscreteδ (c : Discrete H) (M : (smoothModules.{w} J).FullSubcategory) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (smoothModulesToDiscrete hJr).obj (c ⊙ₗ M) ⟶ c ⊙ₗ (smoothModulesToDiscrete hJr).obj M :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  -- By definition, `c` acts on both categories by restriction of scalars.
  (smoothModulesToDiscreteRestrictScalarsIso hJr hJr ((a c.as).symm : A →+* A)
    ((b c.as).symm : (quotients J hJ).lim →+* (quotients J hJ).lim) (hb c.as)
    (symm_toLimQuotients hJr a b hab c.as)).hom.app M

/-- **Extension of smooth modules to the completion is equivariant** for the twisting actions of
`H` through `a` and through `b`: the completion acts on the extension of a twisted smooth module
`T_h M` as it acts on the extension of `M`, precomposed with `(b h)⁻¹`
(`TauCeti.ModuleTower.limSmul_restrictScalars`). The lineators are the identity maps of the
underlying modules. -/
-- `Equivalence.inverseLeftLinear` also makes this inverse of `discreteModulesToSmooth`
-- equivariant, but with lineators built from the unit and counit of the equivalence; the direct
-- construction makes them identities by definition.
@[instance_reducible]
def leftLinearSmoothModulesToDiscrete :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (smoothModulesToDiscrete (hJ := hJ) hJr).LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  { μₗ := smoothModulesToDiscreteμ hJr a b hab hb
    δₗ := smoothModulesToDiscreteδ hJr a b hab hb
    μₗ_naturality_left _ _ := by ext; rfl
    μₗ_naturality_right _ _ _ _ := by ext; rfl
    μₗ_associativity _ _ _ := by ext; rfl
    μₗ_unitality _ := by ext; rfl
    δₗ_naturality_left _ _ := by ext; rfl
    δₗ_naturality_right _ _ _ _ := by ext; rfl
    δₗ_associativity _ _ _ := by ext; rfl
    δₗ_unitality_inv _ := by ext; rfl
    μₗ_comp_δₗ _ _ := by ext; rfl
    δₗ_comp_μₗ _ _ := by ext; rfl }

/-- The lax lineators of `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` are identity
maps. -/
lemma leftLinearSmoothModulesToDiscrete_μₗ_hom_apply (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearSmoothModulesToDiscrete hJr a b hab hb
    (μₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M).hom x = x :=
  (rfl)

/-- The oplax lineators of `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` are identity
maps. -/
lemma leftLinearSmoothModulesToDiscrete_δₗ_hom_apply (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearSmoothModulesToDiscrete hJr a b hab hb
    (δₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M).hom x = x :=
  (rfl)

end Twist

end TauCeti.ModuleTower
