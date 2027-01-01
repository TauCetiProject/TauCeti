/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Sugawara.FirstOrder
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.FirstOrderLoop
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Comparison

/-!
# Infinitesimal loops and the coherent lift along infinitesimal arrows of opers

Let `K` be a field of characteristic zero, and let `Û` be the completed enveloping algebra of
`𝔰𝔩₂((t))` at the critical level, with center `Z`. For a character `χ : Z → K[ε]`, let `C(χ)` be the
category of modules over `K[ε] ⊗[K] Û` which are discrete over `Û` and on which `Z` acts through
`χ`. Let `f ∈ K[ε]` have square zero. For an infinitesimal loop `g = 1 + f z`, with
`z ∈ K[ε] ⊗[K] 𝔰𝔩₂((t))`, multiplication by `1 + f ι(z)` is an isomorphism `θ : T_g M ≅ M` from the
twist of an object `M` of `C(χ)` to `M`
(`TauCeti.CurrentAlgebra.loopActionFirstOrderFiberTwistIso`).

The transports along infinitesimal gauge transformations of `PGL₂`-opers over the dual numbers
`K[ε]` form a coherent equivariant lift (`TauCeti.CurrentAlgebra.infinitesimalOperLift`). This file
shows that its transport functors `T` are compatible with the isomorphisms `θ`: the triangle

```
T_g T M ⟶ T T_g M
     θ ↘   ↙ T θ
        T M
```

commutes. The same holds for the infinitesimal system of every relative lift of the critical
categories, over all Artinian coefficients or over jets, which has a first-order comparison with it.

For the transport `T(ξ)` along a differential, over a general coefficient algebra `S`, the triangle
is `TauCeti.CurrentAlgebra.firstOrderTransportOper_μₗ_comp_loopActionFirstOrderFiberTwistIso`. Its
lineator is multiplication by `1 + e f D_ξ(ι z)`. Here `e = ε` and `f ∈ K[ε]` has square zero, so
that `e f = 0`, and the term of order `e f` is only seen by coefficients such as `S = K[ε, η]`.

## Main definitions

* `TauCeti.CurrentAlgebra.infinitesimalOperFirstOrderFiberTwistIso`: the isomorphism `θ` on the
  critical category of an oper over `K[ε]`.

## Main results

* `TauCeti.CurrentAlgebra.infinitesimalOperLift_μₗ_comp_loopActionFirstOrderFiberTwistIso`: the
  triangle for the coherent lift along infinitesimal arrows of opers.
* `actionTransport_μₗ_comp_loopActionFirstOrderFiberTwistIso`, in the namespace
  `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison`: the triangle for infinitesimal
  systems with a first-order comparison, for instance those of relative lifts.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the action of the Lie algebroid of the isomonodromy groupoid of opers
  by outer derivations.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3.6, for the action of the loop group on the
  affine Kac–Moody algebra, and §10.1 and §10.3, for the equivalences expected between the
  categories attached to gauge equivalent opers.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open LieAlgebra TauCeti.LaurentCoordinateAlgebra TauCeti.UniversalEnvelopingAlgebra
  TauCeti.derivationLieAlgebra
open CategoryTheory.Functor.LaxLeftLinear (μₗ)
open scoped DualNumber LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe v u

section SpecialLinear

open TauCeti.SpecialLinear TauCeti.ProjectiveGeneralLinear

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  {h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  [Invertible (2 : K)] {f : K[ε]} (hf : f * f = 0)
  {p q : InfinitesimalOperGroupoid K K} (g : p ⟶ q)

attribute [local instance] infinitesimalOperLoopAction leftLinearInfinitesimalOperCocycleTransport

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))
local notation "γ" => baseChangeFirstOrderLoopHom f hf hΦ

variable (p) in
/-- **Twists by infinitesimal loops on the critical category of an oper.** For the infinitesimal
loop `g = 1 + f z` of `SL₂`, multiplication by `1 + f ι(z)` is an isomorphism `θ : T_g M ≅ M`,
natural in the object `M` of the critical category of the oper `p` over `K[ε]`. -/
-- This is `loopActionFirstOrderFiberTwistIso`, stated for the action `infinitesimalOperLoopAction`
-- of the coherent lift. Exposed so that the lemmas on the former apply after unfolding.
@[expose] def infinitesimalOperFirstOrderFiberTwistIso
    (z : Multiplicative (K[ε] ⊗[K] currentAlgebra K 𝔤)) :
    actionLeft (relativeDiscreteCentralCharacterModules.{v}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory (Discrete.mk (γ z)) ≅ 𝟭 _ :=
  loopActionFirstOrderFiberTwistIso hf (infinitesimalOperCharacter hΦ hΦs h p)
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center z

-- The isomorphism `θ` on the critical category of the oper `p`, at the loop `1 + f z`.
local notation "θ[" p "," z "]" =>
  infinitesimalOperFirstOrderFiberTwistIso (hΦ := hΦ) (hΦs := hΦs) (h := h) hf p z

/-- **The coherent lift along infinitesimal arrows of opers is infinitesimally equivariant.** Let
`T` be its transport functor along an infinitesimal arrow `g : p ⟶ q`. For the infinitesimal loop
`l = 1 + f z` of `SL₂`, the isomorphism `T_l (T M) ≅ T M` is the composite of the lineator
`T_l (T M) ⟶ T (T_l M)` with the image under `T` of the isomorphism `T_l M ≅ M`. -/
theorem infinitesimalOperLift_μₗ_comp_loopActionFirstOrderFiberTwistIso
    (z : Multiplicative (K[ε] ⊗[K] currentAlgebra K 𝔤))
    (M : (relativeDiscreteCentralCharacterModules.{v}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    letI T := (infinitesimalOperLift.{v} hΦ hΦs h).actionTransport g
    μₗ T (Discrete.mk (γ z)) M ≫ T.map ((θ[p, z]).hom.app M) = (θ[q, z]).hom.app (T.obj M) := by
  rw [infinitesimalOperFirstOrderFiberTwistIso, infinitesimalOperFirstOrderFiberTwistIso,
    loopActionFirstOrderFiberTwistIso_def, loopActionFirstOrderFiberTwistIso_def]
  refine (infinitesimalOperCocycle hΦ hΦs h).lift_actionTransport_μₗ_comp_firstOrderFiberTwistIso
    _ _ _ hf g _ ?_ M
  rw [infinitesimalOperCocycle_correction, infinitesimalOperCocycle_derivation,
    infinitesimalArrowDerivation_def]
  exact baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf _ z

/-- **Infinitesimal systems with a first-order comparison are infinitesimally equivariant.** Let `S`
be an infinitesimal system for the critical categories of opers for `SL₂`, for instance that of a
relative lift over all Artinian coefficients or over jets, with a first-order comparison. Let `T` be
its transport functor along an infinitesimal arrow `g : p ⟶ q` over `K[ε]`. For the infinitesimal
loop `l = 1 + f z`, the isomorphism `T_l (T M) ≅ T M` is the composite of the lineator
`T_l (T M) ⟶ T (T_l M)` with the image under `T` of the isomorphism `T_l M ≅ M`. It is not claimed
that a system or a comparison exists. -/
theorem
    InfinitesimalOperSystem.Comparison.actionTransport_μₗ_comp_loopActionFirstOrderFiberTwistIso
    {S : InfinitesimalOperSystem hΦ hΦs h} (φ : S.Comparison)
    (z : Multiplicative (K[ε] ⊗[K] currentAlgebra K 𝔤))
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    letI T := S.lift.actionTransport g
    μₗ T (Discrete.mk (γ z)) M ≫ T.map ((θ[p, z]).hom.app M) = (θ[q, z]).hom.app (T.obj M) :=
  NatTrans.IsLeftLinear.μₗ_comp_map_eq (φ.actionTransportIso g).inv
    ((θ[q, z]).hom.naturality _)
    (infinitesimalOperLift_μₗ_comp_loopActionFirstOrderFiberTwistIso hf g z M)

end SpecialLinear

end TauCeti.CurrentAlgebra
