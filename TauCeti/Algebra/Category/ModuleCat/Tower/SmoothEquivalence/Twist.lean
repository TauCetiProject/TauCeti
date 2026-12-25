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

* `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete`,
  `TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth`: the two functors of
  `TauCeti.ModuleTower.smoothModulesEquivalence` are equivariant for the twisting actions, with
  identity lineators.
* `TauCeti.ModuleTower.isLeftLinear_smoothModulesEquivalence_unit`,
  `TauCeti.ModuleTower.isLeftLinear_smoothModulesEquivalence_counit`: so are its unit and counit.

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

/-! ### The twisting actions of a monoid -/

section Twist

variable (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  {H : Type*} [Monoid H] (a : H →* RingAut A)

variable (b : letI := limRing (hJ := hJ) hJr; H →* RingAut (quotients J hJ).lim)
  (hab : letI := limRing (hJ := hJ) hJr
    ∀ h x, b h (toLimQuotients J hJ x) = toLimQuotients J hJ (a h x))
  (hb : letI := limRing (hJ := hJ) hJr; ∀ h, Continuous (b h).symm)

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
  letI := limRing (hJ := hJ) hJr
  -- The underlying bijections of `(a h).symm` and `(b h).symm` are by definition the inverses.
  exists_le_comap_of_continuous (f := ((a h).symm : A →+* A)) (hb h)
    (symm_toLimQuotients (φ := (a h).toEquiv) (ψ := (b h).toEquiv) (hab h)) n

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

/-- Extension to the completion commutes with the twists by `h`: this is
`TauCeti.ModuleTower.smoothModulesToDiscreteRestrictScalarsIso` for `(a h)⁻¹` and `(b h)⁻¹`. -/
private def smoothModulesToDiscreteTwistIso (h : H) :=
  letI := limRing (hJ := hJ) hJr
  -- The underlying bijections of `(a h).symm` and `(b h).symm` are by definition the inverses.
  smoothModulesToDiscreteRestrictScalarsIso.{u, w} hJr hJr ((a h).symm : A →+* A)
    ((b h).symm : (quotients J hJ).lim →+* (quotients J hJ).lim) (hb h)
    (symm_toLimQuotients (φ := (a h).toEquiv) (ψ := (b h).toEquiv) (hab h))

/-- The lax linear structure underlying
`TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete`, with lineators the components of the
inverse of `smoothModulesToDiscreteTwistIso`. -/
@[instance_reducible]
private def laxLeftLinearSmoothModulesToDiscrete :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (smoothModulesToDiscrete (hJ := hJ) hJr).LaxLeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  let e (c : Discrete H) := smoothModulesToDiscreteTwistIso.{u, w} hJr a b hab hb c.as
  have μ (c : Discrete H) (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
      ((e c).inv.app M).hom x = x :=
    smoothModulesToDiscreteRestrictScalarsIso_inv_app_hom_apply hJr hJr _ _ _ _ M x
  -- By definition, `c` acts on both categories by restriction of scalars, so the components of
  -- `e c` have the types of the lineators. The morphisms of `Discrete H` are identities. This
  -- leaves the laws for associators and unitors, which are identity maps by definition
  -- (`MonoidHom.restrictScalarsMonoidalLeftAction_actionAssocIso_hom_apply` and its neighbours), as
  -- the lineators are by `μ`.
  { μₗ c M := (e c).inv.app M
    μₗ_naturality_left {c c'} f M := by
      obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
      simp [Subsingleton.elim f (𝟙 c)]
    μₗ_naturality_right c {M N} f := (e c).inv.naturality f
    μₗ_associativity c c' M := by
      ext x; exact (μ (c ⊗ c') M x).trans ((μ c (c' ⊙ₗ M) _).trans (μ c' M x)).symm
    μₗ_unitality M := by ext x; exact (μ (𝟙_ _) M x).symm }

/-- The lineators of `laxLeftLinearSmoothModulesToDiscrete` are isomorphisms. -/
private theorem isIso_laxLeftLinearSmoothModulesToDiscrete_μₗ (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := laxLeftLinearSmoothModulesToDiscrete.{u, w} hJr a b hab hb
    IsIso (μₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M) :=
  letI := limRing (hJ := hJ) hJr
  -- By definition the lineator is this component.
  inferInstanceAs (IsIso ((smoothModulesToDiscreteTwistIso.{u, w} hJr a b hab hb c.as).inv.app M))

/-- **Extension of smooth modules to the completion is equivariant** for the twisting actions of
`H` through `a` and through `b`: the completion acts on the extension of a twisted smooth module
`T_h M` as it acts on the extension of `M`, precomposed with `(b h)⁻¹`
(`TauCeti.ModuleTower.limSmul_restrictScalars`). The lineators are the identity maps of the
underlying modules. -/
-- `Equivalence.inverseLeftLinear` also makes this inverse of `discreteModulesToSmooth`
-- equivariant, but with lineators built from the unit and counit of the equivalence; those of the
-- direct construction are the components of `smoothModulesToDiscreteRestrictScalarsIso`.
@[instance_reducible]
def leftLinearSmoothModulesToDiscrete :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (smoothModulesToDiscrete (hJ := hJ) hJr).LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  letI := laxLeftLinearSmoothModulesToDiscrete.{u, w} hJr a b hab hb
  haveI := isIso_laxLeftLinearSmoothModulesToDiscrete_μₗ.{u, w} hJr a b hab hb
  Functor.LeftLinear.ofLaxLeftLinear (smoothModulesToDiscrete hJr)

/-- The lax lineators of `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` are identity
maps. -/
lemma leftLinearSmoothModulesToDiscrete_μₗ_hom_apply (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearSmoothModulesToDiscrete hJr a b hab hb
    (μₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M).hom x = x := by
  let := limRing (hJ := hJ) hJr
  let := b.discreteModulesMonoidalLeftAction.{w} hb
  let := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  let := laxLeftLinearSmoothModulesToDiscrete.{u, w} hJr a b hab hb
  have := isIso_laxLeftLinearSmoothModulesToDiscrete_μₗ.{u, w} hJr a b hab hb
  rw [leftLinearSmoothModulesToDiscrete, Functor.LeftLinear.ofLaxLeftLinear_μₗ]
  -- By definition the lineator is a component of the inverse of `smoothModulesToDiscreteTwistIso`.
  exact smoothModulesToDiscreteRestrictScalarsIso_inv_app_hom_apply hJr hJr _ _ _ _ M x

/-- The oplax lineators of `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` are identity
maps. -/
lemma leftLinearSmoothModulesToDiscrete_δₗ_hom_apply (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearSmoothModulesToDiscrete hJr a b hab hb
    (δₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M).hom x = x := by
  let := limRing (hJ := hJ) hJr
  let := b.discreteModulesMonoidalLeftAction.{w} hb
  let := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  let := laxLeftLinearSmoothModulesToDiscrete.{u, w} hJr a b hab hb
  have := isIso_laxLeftLinearSmoothModulesToDiscrete_μₗ.{u, w} hJr a b hab hb
  rw [leftLinearSmoothModulesToDiscrete, Functor.LeftLinear.ofLaxLeftLinear_δₗ]
  -- By definition the lax lineator is a component of the inverse of
  -- `smoothModulesToDiscreteTwistIso`.
  refine (DFunLike.congr_fun (congrArg (fun φ ↦ φ.hom.hom) (NatIso.inv_inv_app
    (smoothModulesToDiscreteTwistIso.{u, w} hJr a b hab hb c.as) M)) x).trans ?_
  exact smoothModulesToDiscreteRestrictScalarsIso_hom_app_hom_apply hJr hJr _ _ _ _ M x

/-- The unit of `TauCeti.ModuleTower.smoothModulesEquivalence` is equivariant for the twisting
actions, with the linear structures `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` and
`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth` on the two functors. -/
theorem isLeftLinear_smoothModulesEquivalence_unit :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).functor.LeftLinear (Discrete H) :=
      leftLinearSmoothModulesToDiscrete hJr a b hab hb
    letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).inverse.LeftLinear (Discrete H) :=
      leftLinearDiscreteModulesToSmooth hJr a b hab hb
    NatTrans.IsLeftLinear (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).unit (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).functor.LeftLinear (Discrete H) :=
    leftLinearSmoothModulesToDiscrete hJr a b hab hb
  letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).inverse.LeftLinear (Discrete H) :=
    leftLinearDiscreteModulesToSmooth hJr a b hab hb
  -- On elements, the unit and the action of `c` on it are identity maps by definition, and so are
  -- the lineators by their formulas.
  ⟨fun c M ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    ((leftLinearSmoothModulesToDiscrete_μₗ_hom_apply hJr a b hab hb c M _).trans
      (leftLinearDiscreteModulesToSmooth_μₗ_hom_apply hJr a b hab hb c
        ((smoothModulesToDiscrete hJr).obj M) x)).symm⟩

/-- The counit of `TauCeti.ModuleTower.smoothModulesEquivalence` is equivariant for the twisting
actions, with the linear structures `TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` and
`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth` on the two functors. -/
theorem isLeftLinear_smoothModulesEquivalence_counit :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).functor.LeftLinear (Discrete H) :=
      leftLinearSmoothModulesToDiscrete hJr a b hab hb
    letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).inverse.LeftLinear (Discrete H) :=
      leftLinearDiscreteModulesToSmooth hJr a b hab hb
    NatTrans.IsLeftLinear (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).counit (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).functor.LeftLinear (Discrete H) :=
    leftLinearSmoothModulesToDiscrete hJr a b hab hb
  letI : (smoothModulesEquivalence.{u, w} (hJ := hJ) hJr).inverse.LeftLinear (Discrete H) :=
    leftLinearDiscreteModulesToSmooth hJr a b hab hb
  -- On elements, the counit and the action of `c` on it are identity maps by definition, and so are
  -- the lineators by their formulas.
  ⟨fun c M ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (leftLinearDiscreteModulesToSmooth_μₗ_hom_apply hJr a b hab hb c M _).trans
      (leftLinearSmoothModulesToDiscrete_μₗ_hom_apply hJr a b hab hb c
        ((discreteModulesToSmooth hJr).obj M) x)⟩

end Twist

end TauCeti.ModuleTower
