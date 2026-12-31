/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.FirstOrderLoop
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Comparison

/-!
# Infinitesimal loops and the transport of critical categories

Let `G` be an affine group over a field `K` whose Lie algebra `𝔤` has nondegenerate Killing form,
and let `Û` be the completed enveloping algebra at the critical level, with center `Z`. Let `S` be a
finite-dimensional commutative `K`-algebra, let `e` and `f` be scalars of `S` of square zero, and
let `C(χ)` be the category of modules over `S ⊗[K] Û` which are discrete over `Û` and on which `Z`
acts through a character `χ : Z → S`.

A continuous differential `ξ` on `PGL₂`-opers gives a derivation `D_ξ` of `Û`, and the transport
`T(ξ) : C(χ) ≌ C(χ + e (χ ∘ D_ξ))` by restriction of scalars along `1 + e D_ξ`. An infinitesimal
loop `g = 1 + f z`, for `z ∈ S ⊗[K] 𝔤((t))`, acts on `S ⊗[K] Û` by `1 + f [ι(z), -]`, and
multiplication by `1 + f ι(z)` is an isomorphism `θ : T_g M ≅ M` for `M` in `C(χ)`
(`TauCeti.CurrentAlgebra.firstOrderLoopFiberTwistIso`).

This file shows that `T(ξ)` is equivariant for the infinitesimal loops, for every `G`, and that its
equivariant structure is compatible with the isomorphisms `θ`: the triangle

```
T_g T(ξ) M ⟶ T(ξ) T_g M
         θ ↘    ↙ T(ξ) θ
           T(ξ) M
```

commutes. Its first map is multiplication by `1 + e f D_ξ(ι z)`, in accordance with the identity
`[D_ξ, ad ι(z)] = ad D_ξ(ι z)`. If all loops with coefficients in `S` fix `Z`, the same triangle
commutes for the equivariant structure of `T(ξ)` under all loops.

For the group `SL₂` in characteristic zero, the transports along infinitesimal gauge transformations
of `PGL₂`-opers over the dual numbers `K[ε]` form a coherent equivariant lift
(`TauCeti.CurrentAlgebra.infinitesimalOperLift`). Its transport functors are compatible with the
isomorphisms `θ`, and so are those of every relative lift of the critical categories which has a
first-order comparison with it. Here `e = ε` and `f ∈ K[ε]` has square zero, so that `e f = 0` and
the lineator in the triangle for `T(ξ)` is the identity on elements. The term of order `e f` is only
seen by coefficients such as `S = K[ε, η]`, to which the results on `T(ξ)` apply.

## Main definitions

* `TauCeti.CurrentAlgebra.leftLinearFirstOrderTransportOperFirstOrderLoop`: the equivariant
  structure on `T(ξ)` for the infinitesimal loops.

## Main results

* `leftLinearFirstOrderTransportOperFirstOrderLoop_μₗ_hom_twistElem` and
  `leftLinearFirstOrderTransportOperFirstOrderLoop_δₗ_hom_twistElem`, in the namespace
  `TauCeti.CurrentAlgebra`: the lineators are multiplication by `1 + e f D_ξ(ι z)` and by
  `1 - e f D_ξ(ι z)`.
* `leftLinearFirstOrderTransportOperFirstOrderLoop_μₗ_comp_firstOrderLoopFiberTwistIso` and
  `inverseLeftLinear_firstOrderTransportOper_μₗ_comp_firstOrderLoopFiberTwistIso`, in the same
  namespace: the triangles for `T(ξ)` and for its inverse.
* `TauCeti.CurrentAlgebra.firstOrderTransportOper_μₗ_comp_loopActionFiberTwistIso`: the triangle for
  the action of all loops.
* `TauCeti.CurrentAlgebra.infinitesimalOperLift_μₗ_comp_loopActionFiberTwistIso`: the triangle for
  the coherent lift along infinitesimal arrows of opers.
* `ArtinianLift.InfinitesimalComparison.actionTransport_μₗ_comp_loopActionFiberTwistIso`, in the
  namespace `TauCeti.CurrentAlgebra`: the triangle for relative lifts with a first-order comparison.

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
open LieAlgebra.ofTwoCocycle (envelopingι)
open CategoryTheory.Functor.LaxLeftLinear (μₗ)
open CategoryTheory.Functor.OplaxLeftLinear (δₗ)
open scoped DualNumber LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe v u

section General

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))]
  {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K _) {e f : S} (he : e * e = 0) (hf : f * f = 0)

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)
-- The coefficient extension of `D_ξ`, and the generators `ι(z)` of `S ⊗[K] Û`.
local notation "DS" ξ => derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û)
local notation "ιS" => LinearMap.baseChange S (LinearMap.comp
  (AlgHom.toLinearMap (toCompletedEnveloping Φ hΦ hΦs a))
    (envelopingι (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs) a))
-- The infinitesimal loops `1 + f z`, and the actions of them and of all loops on `S ⊗[K] Û`.
local notation "γ" => baseChangeFirstOrderLoopHom f hf hΦ
local notation "ργ" => baseChangeFirstOrderLoopCompletedEnvelopingRingAut S hΦ hΦs a hf
local notation "ρ" => baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a

variable (ξ : CompletedDifferential Unit K)
  {χ χ' : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S}
  (hχ : (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a)
    (completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
      (tendsto_sugawaraOperLift hΦ hΦs h) ξ)).firstOrderCharacter e he χ = χ')

/-- **The transport `T(ξ)` is equivariant for infinitesimal loops.** At the critical level, for
every group `G`, the equivalence `T(ξ) : C(χ) ≌ C(χ')` commutes coherently with the twists by the
loops `1 + f z`, for `z ∈ S ⊗[K] 𝔤((t))`. -/
@[instance_reducible]
def leftLinearFirstOrderTransportOperFirstOrderLoop :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ'
    (firstOrderTransport.{v} e he (continuousDerivationLieAlgebra.continuous
      (D₀ ξ)) hχ).functor.LeftLinear (Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) :=
  leftLinearFirstOrderTransport _ _ _ he _
    (isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_firstOrderLoop
      h hf ξ) hχ

/-- The lineator `T_g T(ξ) M ⟶ T(ξ) T_g M` for the infinitesimal loop `g = 1 + f z` multiplies the
elements of `M` by `1 + e f (S ⊗ D_ξ) (ι z)`. -/
theorem leftLinearFirstOrderTransportOperFirstOrderLoop_μₗ_hom_twistElem
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) (x : M.obj) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ'
    letI := leftLinearFirstOrderTransportOperFirstOrderLoop.{v} h he hf ξ hχ
    letI T := firstOrderTransport.{v} e he (continuousDerivationLieAlgebra.continuous (D₀ ξ)) hχ
    (μₗ T.functor c M).hom.hom ((ργ).twistElem c (X := (T.functor.obj M).obj) x) =
      (ργ).twistElem c ((1 + (e * f) •
        ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
          (ιS c.as.toAdd)) • x) :=
  leftLinearFirstOrderTransport_μₗ_hom_twistElem_of_eq_neg_smul _ _ _ hf he _ _ hχ
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as)
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M x

/-- The inverse lineator `T(ξ) T_g M ⟶ T_g T(ξ) M` for the infinitesimal loop `g = 1 + f z`
multiplies the elements of `M` by `1 - e f (S ⊗ D_ξ) (ι z)`. -/
theorem leftLinearFirstOrderTransportOperFirstOrderLoop_δₗ_hom_twistElem
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) (x : M.obj) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ'
    letI := leftLinearFirstOrderTransportOperFirstOrderLoop.{v} h he hf ξ hχ
    letI T := firstOrderTransport.{v} e he (continuousDerivationLieAlgebra.continuous (D₀ ξ)) hχ
    (δₗ T.functor c M).hom.hom ((ργ).twistElem c x) =
      (ργ).twistElem c (X := (T.functor.obj M).obj) ((1 - (e * f) •
        ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
          (ιS c.as.toAdd)) • x) :=
  leftLinearFirstOrderTransport_δₗ_hom_twistElem_of_eq_neg_smul _ _ _ hf he _ _ hχ
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as)
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M x

/-- **The infinitesimal equivariance of `T(ξ)`.** For the infinitesimal loop `g = 1 + f z`, the
isomorphism `T_g T(ξ) M ≅ T(ξ) M` is the composite of the lineator `T_g T(ξ) M ⟶ T(ξ) T_g M` with
the image under `T(ξ)` of the isomorphism `T_g M ≅ M`. -/
theorem leftLinearFirstOrderTransportOperFirstOrderLoop_μₗ_comp_firstOrderLoopFiberTwistIso
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ'
    letI := leftLinearFirstOrderTransportOperFirstOrderLoop.{v} h he hf ξ hχ
    letI T := firstOrderTransport.{v} e he (continuousDerivationLieAlgebra.continuous (D₀ ξ)) hχ
    μₗ T.functor c M ≫ T.functor.map ((firstOrderLoopFiberTwistIso hf χ c).hom.app M) =
      (firstOrderLoopFiberTwistIso hf χ' c).hom.app (T.functor.obj M) := by
  rw [firstOrderLoopFiberTwistIso_def, firstOrderLoopFiberTwistIso_def]
  exact leftLinearFirstOrderTransport_μₗ_comp_firstOrderFiberTwistIso (a := ργ) _ _ _ hf
    he _ _ hχ (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as)
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M

/-- **The infinitesimal equivariance of the inverse of `T(ξ)`**, for the equivariant structure
`CategoryTheory.Equivalence.inverseLeftLinear`. -/
theorem inverseLeftLinear_firstOrderTransportOper_μₗ_comp_firstOrderLoopFiberTwistIso
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ').FullSubcategory) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ'
    letI := leftLinearFirstOrderTransportOperFirstOrderLoop.{v} h he hf ξ hχ
    letI T := firstOrderTransport.{v} e he (continuousDerivationLieAlgebra.continuous (D₀ ξ)) hχ
    letI := T.inverseLeftLinear (Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    μₗ T.inverse c M ≫ T.inverse.map ((firstOrderLoopFiberTwistIso hf χ' c).hom.app M) =
      (firstOrderLoopFiberTwistIso hf χ c).hom.app (T.inverse.obj M) := by
  rw [firstOrderLoopFiberTwistIso_def, firstOrderLoopFiberTwistIso_def]
  exact inverseLeftLinear_firstOrderTransport_μₗ_comp_firstOrderFiberTwistIso (a := ργ) _ _ _ hf
    he _ _ hχ (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as)
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M

/-- **The equivariance of `T(ξ)` under all loops, at an infinitesimal loop.** Suppose that the loops
with coefficients in `S` fix the center of `Û`, so that they act on the fibers of `χ` and `χ'` and
`T(ξ)` is equivariant for all of them, through the corrections
`TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection`. For `g = 1 + f z`, the isomorphism
`T_g T(ξ) M ≅ T(ξ) M` is the composite of the lineator `T_g T(ξ) M ⟶ T(ξ) T_g M` with the image
under `T(ξ)` of the isomorphism `T_g M ≅ M`. -/
theorem firstOrderTransportOper_μₗ_comp_loopActionFiberTwistIso
    (hz : ∀ (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (w : Subalgebra.center K Û),
      (ρ) g (1 ⊗ₜ (w : Û)) = 1 ⊗ₜ (w : Û))
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionLoop.{v} χ hz
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionLoop.{v} χ' hz
    haveI hb : IsInnerCorrection ρ (DS ξ) (baseChangeLoopOperCorrection S h ξ) := by
      simpa only [MonoidHom.comp_id, MonoidHom.id_apply] using
        isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift h (.id _)
          (fun g y ↦ by
            rw [MonoidHom.id_apply, ← baseChangeLoopCompletedEnvelopingRingAut_apply]
            exact hz g (sugawaraOperHom hΦ hΦs h y)) ξ
    letI := leftLinearFirstOrderTransport.{v} (a := ρ)
      isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
      baseChangeLoopCompletedEnvelopingRingAut_algebraMap hz he
      (continuousDerivationLieAlgebra.continuous (D₀ ξ)) hb hχ
    letI T := firstOrderTransport.{v} e he (continuousDerivationLieAlgebra.continuous (D₀ ξ)) hχ
    μₗ T.functor (Discrete.mk (γ z)) M ≫
        T.functor.map ((loopActionFiberTwistIso hf χ hz z).hom.app M) =
      (loopActionFiberTwistIso hf χ' hz z).hom.app (T.functor.obj M) := by
  rw [loopActionFiberTwistIso_def, loopActionFiberTwistIso_def]
  exact leftLinearFirstOrderTransport_μₗ_comp_firstOrderFiberTwistIso _ _ _ hf he _ _ hχ _
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ z) M

end General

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
-- The isomorphism `θ` on the critical category of the oper `p`, at the loop `1 + f z`.
local notation "θ[" p "," z "]" => loopActionFiberTwistIso hf
  (infinitesimalOperCharacter hΦ hΦs h p)
  baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center z

/-- **The coherent lift along infinitesimal arrows of opers is infinitesimally equivariant.** Let
`T` be its transport functor along an infinitesimal arrow `g : p ⟶ q`. For the infinitesimal loop
`l = 1 + f z` of `SL₂`, the isomorphism `T_l (T M) ≅ T M` is the composite of the lineator
`T_l (T M) ⟶ T (T_l M)` with the image under `T` of the isomorphism `T_l M ≅ M`. -/
theorem infinitesimalOperLift_μₗ_comp_loopActionFiberTwistIso
    (z : Multiplicative (K[ε] ⊗[K] currentAlgebra K 𝔤))
    (M : (relativeDiscreteCentralCharacterModules.{v}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    letI T := (infinitesimalOperLift.{v} hΦ hΦs h).actionTransport g
    μₗ T (Discrete.mk (γ z)) M ≫ T.map ((θ[p, z]).hom.app M) = (θ[q, z]).hom.app (T.obj M) := by
  rw [loopActionFiberTwistIso_def, loopActionFiberTwistIso_def]
  refine (infinitesimalOperCocycle hΦ hΦs h).lift_actionTransport_μₗ_comp_firstOrderFiberTwistIso
    _ _ _ hf g _ ?_ M
  rw [infinitesimalOperCocycle_correction, infinitesimalOperCocycle_derivation,
    infinitesimalArrowDerivation_def]
  exact baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf _ z

/-- **Relative lifts with a first-order comparison are infinitesimally equivariant.** Let `L` be a
relative lift of the critical categories of opers for `SL₂` with a first-order comparison, and let
`T` be its transport functor along an infinitesimal arrow `g : p ⟶ q` over `K[ε]`. For the
infinitesimal loop `l = 1 + f z`, the isomorphism `T_l (T M) ≅ T M` is the composite of the lineator
`T_l (T M) ⟶ T (T_l M)` with the image under `T` of the isomorphism `T_l M ≅ M`. It is not claimed
that a lift or a comparison exists. -/
theorem ArtinianLift.InfinitesimalComparison.actionTransport_μₗ_comp_loopActionFiberTwistIso
    {L : ArtinianOperLift hΦ hΦs h} (φ : InfinitesimalComparison L)
    (z : Multiplicative (K[ε] ⊗[K] currentAlgebra K 𝔤))
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    letI T := L.infinitesimalRestriction.actionTransport g
    μₗ T (Discrete.mk (γ z)) M ≫ T.map ((θ[p, z]).hom.app M) = (θ[q, z]).hom.app (T.obj M) :=
  NatTrans.IsLeftLinear.μₗ_comp_map_eq (φ.actionTransportIso g).inv
    ((θ[q, z]).hom.naturality _) (infinitesimalOperLift_μₗ_comp_loopActionFiberTwistIso hf g z M)

end SpecialLinear

end TauCeti.CurrentAlgebra
