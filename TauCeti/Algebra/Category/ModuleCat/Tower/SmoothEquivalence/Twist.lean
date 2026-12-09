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

Let a monoid `H` act on `A` and on `Â` by ring automorphisms `a h` and `b h`, compatibly with `ι`,
`b h ∘ ι = ι ∘ a h`, such that each `(b h)⁻¹` is continuous. Twisting modules by these actions
(`MonoidHom.restrictScalarsMonoidalLeftAction`) gives coherent actions of `H` on the discrete
`Â`-modules and on the smooth `A`-modules. For the latter, each `(a h)⁻¹` must carry some `Jₘ`
into each `Jₙ`; this follows from the continuity of `(b h)⁻¹`
(`TauCeti.ModuleTower.exists_forall_mem_of_continuous`), as the topology of `Â` induces the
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

* `TauCeti.ModuleTower.exists_forall_mem_of_continuous`: a map of `A` that extends to a
  continuous map of the completion is continuous for the `J`-adic topology.
* `TauCeti.ModuleTower.limSmul_restrictScalars`: the action of the completion on a module with
  restricted scalars.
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

section Map

/-- **A map extending to a continuous map of the completion is `J`-adically continuous.** If
`f : A → A` and a continuous map `g` of `lim A ⧸ Jₙ` satisfy `g ∘ ι = ι ∘ f` and `f 0 = 0`, then
`f` carries some `Jₘ` into each `Jₙ`. -/
theorem exists_forall_mem_of_continuous {f : A → A} (hf : f 0 = 0)
    {g : (quotients J hJ).lim → (quotients J hJ).lim} (hg : Continuous g)
    (hfg : ∀ x, g (toLimQuotients J hJ x) = toLimQuotients J hJ (f x)) (n : ℕ) :
    ∃ m, ∀ c ∈ J m, f c ∈ J n := by
  have h0 : g 0 ∈ LinearMap.ker ((quotients J hJ).limπ n) := by
    rw [← map_zero (toLimQuotients J hJ), hfg, hf, map_zero]
    exact zero_mem _
  obtain ⟨m, -, hm⟩ := (quotients J hJ).hasBasis_nhds_zero.mem_iff.1
    ((((quotients J hJ).isOpen_ker_limπ n).preimage hg).mem_nhds h0)
  refine ⟨m, fun c hc ↦ ?_⟩
  have hc' : toLimQuotients J hJ c ∈ LinearMap.ker ((quotients J hJ).limπ m) := by
    rwa [← Submodule.mem_comap, comap_toLimQuotients_ker_limπ]
  have hfc := hm hc'
  rwa [Set.mem_preimage, hfg, SetLike.mem_coe, ← Submodule.mem_comap,
    comap_toLimQuotients_ker_limπ] at hfc

/-- **The action of the completion on a module with restricted scalars.** If `f : A →+* A` and a
continuous map `g` of `lim A ⧸ Jₙ` satisfy `g ∘ ι = ι ∘ f`, then the completion acts on the
restriction of scalars of a smooth module `M` along `f` by `x • m = g x • m`. -/
theorem limSmul_restrictScalars {f : A →+* A} {g : (quotients J hJ).lim → (quotients J hJ).lim}
    (hg : Continuous g) (hfg : ∀ x, g (toLimQuotients J hJ x) = toLimQuotients J hJ (f x))
    {M : ModuleCat.{w} A} (hM : smoothModules J M)
    (hM' : smoothModules J ((ModuleCat.restrictScalars f).obj M))
    (x : (quotients J hJ).lim) (m : M) :
    limSmul hM' x m = limSmul hM (g x) m :=
  -- Both sides are locally constant in `x` and extend the action `c • m = f c • m` of `A`. The
  -- restriction of scalars has the same carrier as `M`.
  (congrFun (eq_limSmul_of_isLocallyConstant hM' (m := m)
    (g := (fun y ↦ limSmul hM (g y) m : (quotients J hJ).lim → M))
    ((isLocallyConstant_limSmul hM m).comp_continuous hg) fun c ↦
      ((congrArg (limSmul hM · m) (hfg c)).trans (limSmul_toLimQuotients hM (f c) m)).trans
        (ModuleCat.restrictScalars.smul_def f c m).symm) x).symm

end Map

section Twist

variable (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  {H : Type*} [Monoid H] (a : H →* RingAut A)

variable (b : letI := limRing (hJ := hJ) hJr; H →* RingAut (quotients J hJ).lim)
  (hab : letI := limRing (hJ := hJ) hJr
    ∀ h x, b h (toLimQuotients J hJ x) = toLimQuotients J hJ (a h x))
  (hb : letI := limRing (hJ := hJ) hJr; ∀ h, Continuous (b h).symm)

include hab hb in
/-- If ring automorphisms `a h` of `A` and `b h` of the completion are compatible with `ι`, and
each `(b h)⁻¹` is continuous, then `(a h)⁻¹` pulls each `Jₙ` back to a superset of some `Jₘ`. So
the twists by `a` preserve smooth modules (`MonoidHom.isStableUnderLeftAction_smoothModules`). -/
theorem exists_le_comap_symm (h : H) (n : ℕ) : ∃ m, J m ≤ Ideal.comap (a h).symm (J n) := by
  let := limRing (hJ := hJ) hJr
  refine exists_forall_mem_of_continuous (map_zero _) (hb h) (fun x ↦ ?_) n
  rw [RingEquiv.symm_apply_eq, hab, RingEquiv.apply_symm_apply]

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
    fun h x ↦ by rw [coe_toLimRingHom, hab]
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
    (fun h x ↦ by rw [coe_toLimRingHom, hab]) c M.obj x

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
    (fun h x ↦ by rw [coe_toLimRingHom, hab]) c M.obj x

include hab in
/-- The inverses of compatible automorphisms are compatible. -/
private theorem symm_toLimQuotients (h : H) (x : A) :
    letI := limRing (hJ := hJ) hJr
    (b h).symm (toLimQuotients J hJ x) = toLimQuotients J hJ ((a h).symm x) := by
  let := limRing (hJ := hJ) hJr
  rw [RingEquiv.symm_apply_eq, hab, RingEquiv.apply_symm_apply]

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
  ObjectProperty.homMk <| ModuleCat.ofHom
    (X := (c ⊙ₗ (smoothModulesToDiscrete hJr).obj M).obj)
    (Y := ((smoothModulesToDiscrete hJr).obj (c ⊙ₗ M)).obj)
    { toFun := fun x ↦ x
      map_add' _ _ := rfl
      map_smul' x m := (limSmul_restrictScalars (f := ((a c.as).symm : A →+* A))
        (hb c.as)
        (symm_toLimQuotients hJr a b hab c.as) M.property
        (c ⊙ₗ M).property x m).symm }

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
  ObjectProperty.homMk <| ModuleCat.ofHom
    (X := ((smoothModulesToDiscrete hJr).obj (c ⊙ₗ M)).obj)
    (Y := (c ⊙ₗ (smoothModulesToDiscrete hJr).obj M).obj)
    { toFun := fun x ↦ x
      map_add' _ _ := rfl
      map_smul' x m := limSmul_restrictScalars (f := ((a c.as).symm : A →+* A))
        (hb c.as)
        (symm_toLimQuotients hJr a b hab c.as) M.property
        (c ⊙ₗ M).property x m }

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
