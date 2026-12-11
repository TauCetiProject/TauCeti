/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem

/-!
# The multiplicative level problem

Let `N ≥ 1`. A **multiplicative level structure** of level `N` on an elliptic curve `E` over a
scheme `S` is a closed immersion of group schemes `α : μ_{N,S} ↪ E[N]` from the group scheme of
`N`-th roots of unity (`TauCeti.GroupScheme.mu`) to the `N`-torsion of `E`: a homomorphism of group
schemes over `S` whose underlying morphism of schemes is a closed immersion.

Let `g : E' ⟶ E` be a morphism of elliptic curves which lies over `f : S' ⟶ S`, forms a pullback
square with the structure morphisms and carries zero to zero. Then `E'[N]` is the base change of
`E[N]` (`EllipticCurveGeom.isPullback_torsionMap`) and `μ_{N,S'}` is the base change of `μ_{N,S}`
(`GroupScheme.isPullback_muBaseChangeMap`), so a morphism `α : μ_{N,S} ⟶ E[N]` over `S` has a base
change `μ_{N,S'} ⟶ E'[N]` over `S'` (`EllipticCurveGeom.muHomPullback`). It is characterised by its
composite with `E'[N] ⟶ E' ⟶ E` (`EllipticCurveGeom.eq_muHomPullback_iff`), and it is a pullback
of `α` along `E'[N] ⟶ E[N]` (`EllipticCurveGeom.isPullback_muHomPullback`). Both group laws
are compatible with base change (`EllipticCurveGeom.mul_left_torsionMap` and
`GroupScheme.mul_left_muBaseChangeMap`), so the base change of a homomorphism is a homomorphism, and
the base change of a closed immersion is a closed immersion. Base change is functorial, so the
multiplicative level structures form a moduli problem over `Ell/B` for every `N ≥ 1`
(`ModuliProblem.multiplicativeLevel`): isomorphisms carry the immersion to the immersion, and
pull-back is base change.

For a unit `a` of `ℤ/Nℤ`, precomposition with the power map `[a] : ζ ↦ ζ^a` of `μ_N` gives the
diamond operator `⟨a⟩(E, α) = (E, α ∘ [a])`; these form an action of `(ℤ/Nℤ)ˣ` on the problem by
automorphisms (`ModuliProblem.multiplicativeLevelDiamond`).

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.muHomPullback`: the base change of a morphism
  `μ_{N,S} ⟶ E[N]` over `S`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevel B N`: the multiplicative level
  problem over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelEquiv`: its level structures on an
  object `(E/S)` of `Ell/B` are the closed immersions of group schemes `μ_{N,S} ↪ E[N]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelDiamond B N`: the diamond action of
  `(ℤ/Nℤ)ˣ`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.mul_left_torsionMap`: the morphism `E'[n] ⟶ E[n]`
  induced by a base change square carries the group law of `E'[n]` to that of `E[n]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_muHomPullback`: the base change of
  `α : μ_{N,S} ⟶ E[N]` is the base change of `α` along `E'[N] ⟶ E[N]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelEquiv_map`: the pull-back of a level
  structure along an arrow of `Ell/B` is its base change.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4: moduli problems over
  `Ell`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry MonObj
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}

section Torsion

variable (n : ℤ) (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

include hg h0

/-- **The `n`-torsion of a base change square is multiplicative.** For a morphism `g : E' ⟶ E` of
elliptic curves forming a pullback square over `f : S' ⟶ S` and carrying zero to zero, the induced
morphism `E'[n] ⟶ E[n]` carries the group law of `E'[n]` to that of `E[n]`. -/
@[reassoc]
theorem mul_left_torsionMap :
    μ[(E'.torsion n).X].left ≫ torsionMap n hg h0 =
      pullback.map _ _ _ _ (torsionMap n hg h0) (torsionMap n hg h0) f
          (torsionMap_hom n hg h0).symm (torsionMap_hom n hg h0).symm ≫
        μ[(E.torsion n).X].left := by
  -- compare after the inclusion into `E`, where `g` carries the addition of `E'` to that of `E`
  have h' := congrArg Over.Hom.left (IsMonHom.mul_hom (E'.torsionι n))
  have h := congrArg Over.Hom.left (IsMonHom.mul_hom (E.torsionι n))
  simp only [Over.comp_left, mul_left] at h h'
  rw [← cancel_mono (E.torsionι n).left, Category.assoc, Category.assoc, torsionMap_torsionι,
    reassoc_of% h', addition_comp_of_isPullback hg h0, h, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp [Over.tensorHom_left]

end Torsion

section Mu

variable (N : ℕ) [NeZero N] (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

include hg h0

/-- **The base change of a morphism `μ_{N,S} ⟶ E[N]`.** For a morphism `g : E' ⟶ E` of elliptic
curves forming a pullback square over `f : S' ⟶ S` and carrying zero to zero, the base change of a
morphism `α : μ_{N,S} ⟶ E[N]` over `S` is the morphism `μ_{N,S'} ⟶ E'[N]` over `S'` whose composite
with `E'[N] ⟶ E[N]` is `μ_{N,S'} ⟶ μ_{N,S}` followed by `α` (`muHomPullback_left_torsionMap`). -/
noncomputable def muHomPullback (α : (GroupScheme.mu S N).X ⟶ (E.torsion N).X) :
    (GroupScheme.mu S' N).X ⟶ (E'.torsion N).X :=
  Over.homMk ((isPullback_torsionMap N hg h0).lift (GroupScheme.muBaseChangeMap N f ≫ α.left)
      (GroupScheme.mu S' N).X.hom (by rw [Category.assoc, Over.w, GroupScheme.muBaseChangeMap_hom]))
    ((isPullback_torsionMap N hg h0).lift_snd _ _ _)

variable (α : (GroupScheme.mu S N).X ⟶ (E.torsion N).X)

/-- The base change of `α`, followed by `E'[N] ⟶ E[N]`, is `μ_{N,S'} ⟶ μ_{N,S}` followed by
`α`. -/
@[reassoc (attr := simp)]
theorem muHomPullback_left_torsionMap :
    (muHomPullback N hg h0 α).left ≫ torsionMap N hg h0 =
      GroupScheme.muBaseChangeMap N f ≫ α.left :=
  (isPullback_torsionMap N hg h0).lift_fst _ _ _

/-- The base change of `α`, followed by `E'[N] ⟶ E' ⟶ E`, is `μ_{N,S'} ⟶ μ_{N,S}` followed by
`α` and `E[N] ⟶ E`. -/
@[reassoc (attr := simp)]
theorem muHomPullback_left_torsionι :
    (muHomPullback N hg h0 α).left ≫ (E'.torsionι N).left ≫ g =
      GroupScheme.muBaseChangeMap N f ≫ α.left ≫ (E.torsionι N).left := by
  rw [← torsionMap_torsionι N hg h0, muHomPullback_left_torsionMap_assoc]

/-- **Characterisation of the base change.** A morphism `β : μ_{N,S'} ⟶ E'[N]` over `S'` is the
base change of `α` exactly when its composite with `E'[N] ⟶ E' ⟶ E` is `μ_{N,S'} ⟶ μ_{N,S}`
followed by `α` and `E[N] ⟶ E`. -/
theorem eq_muHomPullback_iff (β : (GroupScheme.mu S' N).X ⟶ (E'.torsion N).X) :
    β = muHomPullback N hg h0 α ↔
      β.left ≫ (E'.torsionι N).left ≫ g =
        GroupScheme.muBaseChangeMap N f ≫ α.left ≫ (E.torsionι N).left := by
  refine ⟨fun h ↦ h ▸ muHomPullback_left_torsionι N hg h0 α, fun h ↦ ?_⟩
  rw [← muHomPullback_left_torsionι N hg h0 α, ← torsionMap_torsionι N hg h0] at h
  ext1
  refine (isPullback_torsionMap N hg h0).hom_ext
    ((cancel_mono (E.torsionι N).left).mp (by simpa only [Category.assoc] using h)) ?_
  simp only [Over.w]

/-- **The base change of `α` is a pullback of `α`**: the square formed by `μ_{N,S'} ⟶ μ_{N,S}`, the
base change of `α`, `α` and `E'[N] ⟶ E[N]` is a pullback square. -/
theorem isPullback_muHomPullback :
    IsPullback (GroupScheme.muBaseChangeMap N f) (muHomPullback N hg h0 α).left α.left
      (torsionMap N hg h0) :=
  .of_bot (by rw [Over.w, Over.w]; exact GroupScheme.isPullback_muBaseChangeMap N f)
    (muHomPullback_left_torsionMap N hg h0 α).symm (isPullback_torsionMap N hg h0)

/-- The base change of a closed immersion `μ_{N,S} ⟶ E[N]` is a closed immersion. -/
instance isClosedImmersion_muHomPullback_left [IsClosedImmersion α.left] :
    IsClosedImmersion (muHomPullback N hg h0 α).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_muHomPullback N hg h0 α)
    ‹_›

/-- The base change of a homomorphism of group schemes `μ_{N,S} ⟶ E[N]` is a homomorphism. -/
instance isMonHom_muHomPullback [IsMonHom α] : IsMonHom (muHomPullback N hg h0 α) where
  one_hom := by
    ext1
    refine (isPullback_torsionMap N hg h0).hom_ext ?_ (by simp only [Over.comp_left,
      Category.assoc, Over.w])
    have h := congrArg Over.Hom.left (IsMonHom.one_hom α)
    simp only [Over.comp_left] at h
    rw [Over.comp_left, Category.assoc, muHomPullback_left_torsionMap,
      GroupScheme.one_left_muBaseChangeMap_assoc, h,
      Over.one_left_comp_of_mul_left_comp (torsionMap_hom N hg h0) (mul_left_torsionMap N hg h0)]
  mul_hom := by
    ext1
    refine (isPullback_torsionMap N hg h0).hom_ext ?_ (by simp only [Over.comp_left,
      Category.assoc, Over.w])
    have h := congrArg Over.Hom.left (IsMonHom.mul_hom α)
    simp only [Over.comp_left] at h
    rw [Over.comp_left, Category.assoc, muHomPullback_left_torsionMap,
      GroupScheme.mul_left_muBaseChangeMap_assoc, h, Over.comp_left, Category.assoc,
      mul_left_torsionMap, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [Over.tensorHom_left]

/-- Base change commutes with precomposition by the power maps of `μ_N`. -/
theorem muHomPullback_muPow (a : ZMod N) :
    muHomPullback N hg h0 ((GroupScheme.muPow S N a).hom.hom ≫ α) =
      (GroupScheme.muPow S' N a).hom.hom ≫ muHomPullback N hg h0 α :=
  ((eq_muHomPullback_iff N hg h0 _ _).mpr (by
    simp [GroupScheme.muPow_left_muBaseChangeMap_assoc])).symm

end Mu

end EllipticCurveGeom

namespace ModuliProblem

variable {B : Scheme.{u}}

variable (B) (N : ℕ) [NeZero N]

/-- **The multiplicative level problem** over `Ell/B`. A level structure on an object `(E/S)` of
`Ell/B` is a closed immersion of group schemes `μ_{N,S} ↪ E[N]` (`multiplicativeLevelEquiv`), and
it pulls back along an arrow of `Ell/B` by base change (`multiplicativeLevelEquiv_map`). -/
noncomputable def multiplicativeLevel : ModuliProblem B where
  obj X := ULift.{u + 1}
    {α : (GroupScheme.mu X.unop.base N).X ⟶ (X.unop.curve.torsion N).X //
      IsMonHom α ∧ IsClosedImmersion α.left}
  map φ := TypeCat.ofHom fun α ↦
    ⟨⟨EllipticCurveGeom.muHomPullback N φ.unop.isPullback φ.unop.zero_total α.down.val, by
      obtain ⟨_, _⟩ := α.down.property
      exact ⟨inferInstance, inferInstance⟩⟩⟩
  map_id X := by
    ext α
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_muHomPullback_iff _ _ _ _ _).mpr
      (by simp)).symm
  map_comp φ ψ := by
    ext α
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_muHomPullback_iff _ _ _ _ _).mpr
      (by simp [GroupScheme.muBaseChangeMap_comp])).symm

variable {B N}

/-- The level structures of the multiplicative level problem on an object `(E/S)` of `Ell/B` are
the closed immersions of group schemes `μ_{N,S} ↪ E[N]`. -/
noncomputable def multiplicativeLevelEquiv (X : EllObj B) :
    (multiplicativeLevel B N).obj (op X) ≃
      {α : (GroupScheme.mu X.base N).X ⟶ (X.curve.torsion N).X //
        IsMonHom α ∧ IsClosedImmersion α.left} :=
  Equiv.ulift

/-- The pull-back of a multiplicative level structure along an arrow `φ` of `Ell/B` is its base
change along `φ`. -/
@[simp]
theorem multiplicativeLevelEquiv_map {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (multiplicativeLevel B N).obj (op Y)) :
    (multiplicativeLevelEquiv X ((multiplicativeLevel B N).map φ.op α)).val =
      EllipticCurveGeom.muHomPullback N φ.isPullback φ.zero_total
        (multiplicativeLevelEquiv Y α).val :=
  (rfl)

/-- Two morphisms into the multiplicative level problem agree if they agree on every level
structure. -/
@[ext]
theorem multiplicativeLevel_hom_ext {P : ModuliProblem B} {f g : P ⟶ multiplicativeLevel B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (multiplicativeLevelEquiv X (f.app (op X) α)).val =
        (multiplicativeLevelEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext X α
  exact (multiplicativeLevelEquiv X.unop).injective (Subtype.ext (h X.unop α))

section Diamond

/-- The diamond operator `⟨a⟩ : (E, α) ↦ (E, α ∘ [a])` of a unit `a` of `ℤ/Nℤ`, as an endomorphism
of the multiplicative level problem; `[a]` is the power map `ζ ↦ ζ^a` of `μ_N`. -/
noncomputable def multiplicativeLevelDiamondHom (a : (ZMod N)ˣ) :
    multiplicativeLevel B N ⟶ multiplicativeLevel B N where
  app X := TypeCat.ofHom fun α ↦
    ⟨⟨(GroupScheme.muPow X.unop.base N a).hom.hom ≫ α.down.val, by
      obtain ⟨_, _⟩ := α.down.property
      exact ⟨inferInstance, by rw [Over.comp_left]; infer_instance⟩⟩⟩
  naturality X Y φ := by
    ext α
    exact ULift.ext (Subtype.ext (EllipticCurveGeom.muHomPullback_muPow N φ.unop.isPullback
      φ.unop.zero_total α.down.val a).symm)

/-- The diamond operator `⟨a⟩` precomposes a level structure with the power map `[a]`. -/
@[simp]
theorem multiplicativeLevelEquiv_multiplicativeLevelDiamondHom_app (a : (ZMod N)ˣ) (X : EllObj B)
    (α : (multiplicativeLevel B N).obj (op X)) :
    (multiplicativeLevelEquiv X ((multiplicativeLevelDiamondHom a).app (op X) α)).val =
      (GroupScheme.muPow X.base N a).hom.hom ≫ (multiplicativeLevelEquiv X α).val :=
  (rfl)

/-- The diamond operators compose by multiplying units: `⟨a⟩ ∘ ⟨b⟩ = ⟨ab⟩`. -/
theorem multiplicativeLevelDiamondHom_mul (a b : (ZMod N)ˣ) :
    multiplicativeLevelDiamondHom (a * b) =
      multiplicativeLevelDiamondHom (B := B) b ≫ multiplicativeLevelDiamondHom a := by
  ext X α : 2
  simp [Units.val_mul, GroupScheme.muPow_mul]

/-- The diamond operator of the unit `1` is the identity. -/
@[simp]
theorem multiplicativeLevelDiamondHom_one :
    multiplicativeLevelDiamondHom (B := B) (1 : (ZMod N)ˣ) = 𝟙 _ := by
  ext X α : 2
  simp

variable (B N) in
/-- **The diamond operators** `⟨a⟩(E, α) = (E, α ∘ [a])`, for the units `a` of `ℤ/Nℤ`, as an
action of `(ℤ/Nℤ)ˣ` on the multiplicative level problem by automorphisms. -/
noncomputable def multiplicativeLevelDiamond : (ZMod N)ˣ →* Aut (multiplicativeLevel B N) where
  toFun a := .of
    { hom := multiplicativeLevelDiamondHom a
      inv := multiplicativeLevelDiamondHom a⁻¹
      hom_inv_id := by rw [← multiplicativeLevelDiamondHom_mul, inv_mul_cancel,
        multiplicativeLevelDiamondHom_one]
      inv_hom_id := by rw [← multiplicativeLevelDiamondHom_mul, mul_inv_cancel,
        multiplicativeLevelDiamondHom_one] }
  map_one' := Aut.ext (Iso.ext multiplicativeLevelDiamondHom_one)
  map_mul' a b := Aut.ext (Iso.ext (multiplicativeLevelDiamondHom_mul a b))

/-- The automorphism `⟨a⟩` of the multiplicative level problem is
`multiplicativeLevelDiamondHom a`. -/
@[simp]
theorem multiplicativeLevelDiamond_asIso_hom (a : (ZMod N)ˣ) :
    (multiplicativeLevelDiamond B N a).asIso.hom = multiplicativeLevelDiamondHom a :=
  (rfl)

end Diamond

end ModuliProblem

end TauCeti.AlgebraicGeometry
