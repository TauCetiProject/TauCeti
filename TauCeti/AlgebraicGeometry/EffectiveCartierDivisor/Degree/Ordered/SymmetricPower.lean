/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.Cover
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.SymmetricPower
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.Data.Fintype.Perm
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Sections
import TauCeti.CategoryTheory.EffectiveEpi.Over

/-!
# The symmetric power as the scheme of effective divisors

For a proper smooth geometrically integral curve over an integral locally Noetherian base,
the scheme representing degree-`n` effective divisors is the invariant quotient of the
ordered power by coordinate permutations. The ordered divisor map is the quotient projection
under this identification. In particular, permutation-invariant morphisms descend along
that map to arbitrary targets over the base.

## References

* The Stacks Project, Tag 0B9I, moduli of divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section KernelPairPoints

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))
  {n : ℕ}

private def permutationPoint {T : Scheme.{u}}
    (η : T ⟶ (tensorPow (Over.mk f) n).left) (σ : Equiv.Perm (Fin n)) :
    𝟙_ (Over T) ⟶ Over.mk (pullback.snd
      (pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left) η) :=
  Over.homMk
    (pullback.lift (η ≫ orderedDivisorPermutationGraph f e σ) (𝟙 _) (by
      rw [Category.id_comp, Category.assoc, orderedDivisorPermutationGraph_fst, Category.comp_id]))
    (pullback.lift_snd _ _ _)

@[reassoc]
private theorem permutationPoint_fst {T : Scheme.{u}} (η : T ⟶ (tensorPow (Over.mk f) n).left)
    (σ : Equiv.Perm (Fin n)) :
    (permutationPoint f e η σ).left ≫ pullback.fst
      (pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left) η =
      η ≫ orderedDivisorPermutationGraph f e σ :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem permutationPoint_fst_fst {T : Scheme.{u}}
    (η : T ⟶ (tensorPow (Over.mk f) n).left) (σ : Equiv.Perm (Fin n)) :
    (permutationPoint f e η σ).left ≫ pullback.fst
      (pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left) η ≫
      pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left = η := by
  rw [permutationPoint_fst_assoc, orderedDivisorPermutationGraph_fst, Category.comp_id]

@[reassoc]
private theorem permutationPoint_fst_snd {T : Scheme.{u}}
    (η : T ⟶ (tensorPow (Over.mk f) n).left) (σ : Equiv.Perm (Fin n)) :
    (permutationPoint f e η σ).left ≫ pullback.fst
      (pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left) η ≫
      pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left =
        η ≫ (tensorPow.perm (Over.mk f) σ).left := by
  rw [permutationPoint_fst_assoc, orderedDivisorPermutationGraph_snd]

end KernelPairPoints

section SeparatedTarget

variable {X S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))
  {n : ℕ}

local instance instSmoothSymmetricPower : Smooth f := SmoothOfRelativeDimension.smooth 1 f

omit [IsIntegral S] [IsLocallyNoetherian S] [IsProper f] [GeometricallyIntegral f] in
private theorem tensorPow_π_injective [Nonempty X] :
    Function.Injective (tensorPow.π (Over.mk f) n) := by
  apply tensorPow.π_injective _ n
  intro h
  exact f.pullback_fst_ne_snd_of_smoothOfRelativeDimension one_ne_zero
    (by simpa only [Over.fst_left, Over.snd_left, Over.mk_hom] using congrArg (fun g ↦ g.left) h)

private theorem tensorPow_perm_generic_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      (tensorPow (Over.mk f) n).left.fromSpecStalk
        (genericPoint (tensorPow (Over.mk f) n).left) ≫ (tensorPow.perm (Over.mk f) σ).left) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have he : tensorPow.perm (Over.mk f) σ = tensorPow.perm (Over.mk f) τ := by
    apply Over.OverMorphism.ext
    have : IsProper (tensorPow (Over.mk f) n).hom := isProper_tensorPow_mk_hom f n
    exact ext_of_isDominant_of_isSeparated (tensorPow (Over.mk f) n).hom
      ((Over.w _).trans (Over.w _).symm) _ h
  have : Nonempty X := by
    let : IsIntegral X := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f
    infer_instance
  apply tensorPow_π_injective f
  simpa using congrArg (fun a ↦ a ≫ tensorPow.π (Over.mk f) n i) he

omit [IsIntegral S] [IsLocallyNoetherian S] [GeometricallyIntegral f] in
private theorem permutationPoint_injective {T : Scheme.{u}}
    (η : T ⟶ (tensorPow (Over.mk f) n).left)
    (hη : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      η ≫ (tensorPow.perm (Over.mk f) σ).left)) :
    Function.Injective (permutationPoint f e η) := by
  intro σ τ h
  apply hη
  refine (permutationPoint_fst_snd f e η σ).symm.trans ?_
  rw [h]
  exact permutationPoint_fst_snd f e η τ

omit [IsIntegral S] [IsLocallyNoetherian S] [GeometricallyIntegral f] in
private theorem kernelPair_comp_structureMap
    {Y : Over S} (s : tensorPow (Over.mk f) n ⟶ Y) :
    pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫
        s.left ≫ Y.hom =
      pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫
        s.left ≫ Y.hom := by
  rw [Over.w, ← Over.w (orderedDivisorCover f e n)]
  exact pullback.condition_assoc (H n).hom

omit [IsIntegral S] [IsLocallyNoetherian S] [GeometricallyIntegral f] in
private theorem kernelPair_comp_eq_after_baseChange
    {K : Type u} [Field K] (η : Spec (.of K) ⟶ (tensorPow (Over.mk f) n).left)
    (hη : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      η ≫ (tensorPow.perm (Over.mk f) σ).left))
    {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    pullback.fst
        (pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left) η ≫
        pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left =
      pullback.fst
        (pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left) η ≫
        pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫
        s.left := by
  let q := (orderedDivisorCover f e n).left
  let a := pullback.fst q q
  let g := pullback.snd a η
  let p : Spec (.of K) := IsLocalRing.closedPoint _
  have : IsFinite g := inferInstanceAs (IsFinite (pullback.snd a η))
  refine g.hom_ext_of_finrank_eq_card_sections (permutationPoint f e η)
    (permutationPoint_injective f e η hη) p ?_ fun σ ↦ ?_
  · rw [Fintype.card_perm, Fintype.card_fin]
    exact (Scheme.Hom.finrank_pullback_snd a η p).trans
      ((Scheme.Hom.finrank_pullback_fst q q (η p)).trans
        (finrank_orderedDivisorCover_left f e n _))
  · rw [permutationPoint_fst_fst_assoc, permutationPoint_fst_snd_assoc,
      ← Over.comp_left, hs]

/-- A symmetric morphism from the ordered power of a smooth proper geometrically
integral curve to a separated scheme coequalizes the full ordered-divisor kernel pair. -/
private theorem orderedDivisorCover_kernelPair_comp_eq_of_forall_perm_comp_eq
    {Y : Over S} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left =
      pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left := by
  let P := (tensorPow (Over.mk f) n).left
  have : IsIntegral P := inferInstanceAs (IsIntegral (tensorPow (Over.mk f) n).left)
  let η : Spec (.of (tensorPow (Over.mk f) n).left.functionField) ⟶ P :=
    P.fromSpecStalk (genericPoint (tensorPow (Over.mk f) n).left)
  let q := (orderedDivisorCover f e n).left
  let a := pullback.fst q q
  let b := pullback.snd q q
  have hw : (a ≫ s.left) ≫ Y.hom = (b ≫ s.left) ≫ Y.hom := by
    simpa only [Category.assoc] using kernelPair_comp_structureMap f e s
  have : QuasiSeparatedSpace P :=
    IsLocallyNoetherian.quasiSeparatedSpace (X := (tensorPow (Over.mk f) n).left)
  have : QuasiCompact η := quasiCompact_of_compactSpace η
  have : IsReduced P := isReduced_of_isIntegral (X := (tensorPow (Over.mk f) n).left)
  have : IsDominant η :=
    isDominant_fromSpecStalk_genericPoint (X := (tensorPow (Over.mk f) n).left)
  have : IsSchemeTheoreticallyDominant η := IsSchemeTheoreticallyDominant.of_isDominant η
  have : Flat a := inferInstanceAs (Flat (pullback.fst q q))
  exact ext_of_isSchemeTheoreticallyDominant (pullback.fst a η) Y.hom hw
    (kernelPair_comp_eq_after_baseChange f e η (tensorPow_perm_generic_injective f) s hs)

private theorem orderedDivisorCover_desc_compat {Y : Over S} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s)
    {Z : Over S} (a b : Z ⟶ tensorPow (Over.mk f) n)
    (hab : a ≫ orderedDivisorCover f e n = b ≫ orderedDivisorCover f e n) : a ≫ s = b ≫ s :=
  Over.comp_eq_of_kernelPair_comp_eq (orderedDivisorCover f e n) s
    (orderedDivisorCover_kernelPair_comp_eq_of_forall_perm_comp_eq f e s hs) a b hab

/-- Descend a permutation-invariant morphism through the ordered divisor cover. -/
private def orderedDivisorCoverDescOfSeparated {Y : Over S} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    H n ⟶ Y :=
  EffectiveEpi.desc (orderedDivisorCover f e n) s (orderedDivisorCover_desc_compat f e s hs)

/-- The descended morphism agrees with the original morphism on ordered tuples. -/
private theorem orderedDivisorCover_comp_descOfSeparated
    {Y : Over S} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    orderedDivisorCover f e n ≫ orderedDivisorCoverDescOfSeparated f e s hs = s := by
  unfold orderedDivisorCoverDescOfSeparated
  exact EffectiveEpi.fac (orderedDivisorCover f e n) s (orderedDivisorCover_desc_compat f e s hs)

end SeparatedTarget

section OrderedCover

variable {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy (H d))

include e in
/-- The ordered divisor cover supplies invariant affine opens for the permutation action. -/
theorem hasInvariantAffineCover_tensorPowPermAction :
    InvariantQuotient.HasInvariantAffineCover (tensorPowPermAction f n) := by
  apply InvariantQuotient.hasInvariantAffineCover_of_isAffineHom (orderedDivisorCover f e n).left
  intro σ
  rw [tensorPowPermAction_asIso_hom, ← Over.comp_left, tensorPow_perm_comp_orderedDivisorCover]

/-- Descending the ordered divisor map through the invariant quotient gives the map to the
scheme `H n` representing degree-`n` relative effective Cartier divisors. -/
def symmetricPowerToDivisorScheme : symmetricPower f n ⟶ H n :=
  symmetricPower.desc f n (hasInvariantAffineCover_tensorPowPermAction f n e)
    (orderedDivisorCover f e n) (tensorPow_perm_comp_orderedDivisorCover f e)

/-- The natural map agrees with the ordered divisor cover when precomposed with the projection. -/
@[reassoc (attr := simp)]
theorem symmetricPowerProjection_comp_symmetricPowerToDivisorScheme :
    symmetricPowerProjection f n (hasInvariantAffineCover_tensorPowPermAction f n e) ≫
      symmetricPowerToDivisorScheme f n e = orderedDivisorCover f e n :=
  symmetricPowerProjection_comp_desc f n (hasInvariantAffineCover_tensorPowPermAction f n e) _ _

end OrderedCover

section Curve

variable {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
  [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy (H d))

include e in
private theorem isSeparated_symmetricPower_of_orderedDivisorCover :
    IsSeparated (symmetricPower f n).hom :=
  isSeparated_symmetricPower_hom f n (hasInvariantAffineCover_tensorPowPermAction f n e)

variable [IsIntegral S] [IsLocallyNoetherian S] [GeometricallyIntegral f]

private def divisorSchemeToSymmetricPower : H n ⟶ symmetricPower f n := by
  have := isSeparated_symmetricPower_of_orderedDivisorCover f n e
  exact orderedDivisorCoverDescOfSeparated f e
    (symmetricPowerProjection f n (hasInvariantAffineCover_tensorPowPermAction f n e))
    (tensorPow_perm_comp_symmetricPowerProjection f n _)

private theorem orderedDivisorCover_comp_divisorSchemeToSymmetricPower :
    orderedDivisorCover f e n ≫ divisorSchemeToSymmetricPower f n e =
      symmetricPowerProjection f n (hasInvariantAffineCover_tensorPowPermAction f n e) := by
  have := isSeparated_symmetricPower_of_orderedDivisorCover f n e
  exact orderedDivisorCover_comp_descOfSeparated f e
    (symmetricPowerProjection f n (hasInvariantAffineCover_tensorPowPermAction f n e))
    (tensorPow_perm_comp_symmetricPowerProjection f n _)

/-- Over an integral locally Noetherian base, the symmetric power of a proper smooth
geometrically integral curve is canonically isomorphic to the scheme `H n` representing
degree-`n` relative effective Cartier divisors. -/
def symmetricPowerIsoDivisorScheme : symmetricPower f n ≅ H n where
  hom := symmetricPowerToDivisorScheme f n e
  inv := divisorSchemeToSymmetricPower f n e
  hom_inv_id := by
    apply symmetricPower.hom_ext f n (hasInvariantAffineCover_tensorPowPermAction f n e)
    rw [← Category.assoc, symmetricPowerProjection_comp_symmetricPowerToDivisorScheme,
      orderedDivisorCover_comp_divisorSchemeToSymmetricPower, Category.comp_id]
  inv_hom_id := by
    apply orderedDivisorCover_hom_ext f e
    rw [← Category.assoc, orderedDivisorCover_comp_divisorSchemeToSymmetricPower,
      symmetricPowerProjection_comp_symmetricPowerToDivisorScheme, Category.comp_id]

/-- The forward comparison is the descent of the ordered divisor map. -/
@[simp]
theorem symmetricPowerIsoDivisorScheme_hom :
    (symmetricPowerIsoDivisorScheme f n e).hom = symmetricPowerToDivisorScheme f n e :=
  (rfl)

/-- The inverse comparison carries the ordered divisor cover back to the quotient projection. -/
@[reassoc (attr := simp)]
theorem orderedDivisorCover_comp_symmetricPowerIsoDivisorScheme_inv :
    orderedDivisorCover f e n ≫ (symmetricPowerIsoDivisorScheme f n e).inv =
      symmetricPowerProjection f n (hasInvariantAffineCover_tensorPowPermAction f n e) := by
  rw [← symmetricPowerProjection_comp_symmetricPowerToDivisorScheme,
    ← symmetricPowerIsoDivisorScheme_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {n} in
/-- Descend a permutation-invariant morphism through the ordered divisor cover. -/
def orderedDivisorCoverDesc {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    H n ⟶ Y :=
  (symmetricPowerIsoDivisorScheme f n e).inv ≫
    symmetricPower.desc f n (hasInvariantAffineCover_tensorPowPermAction f n e) s hs

variable {n} in
/-- The descended morphism agrees with the original morphism on ordered tuples. -/
@[reassoc (attr := simp)]
theorem orderedDivisorCover_comp_orderedDivisorCoverDesc {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    orderedDivisorCover f e n ≫ orderedDivisorCoverDesc f e s hs = s := by
  rw [orderedDivisorCoverDesc, ← Category.assoc,
    orderedDivisorCover_comp_symmetricPowerIsoDivisorScheme_inv, symmetricPowerProjection_comp_desc]

variable {n} in
/-- A permutation-invariant morphism into any scheme over the base descends uniquely from ordered
tuples to effective divisors. -/
theorem existsUnique_orderedDivisorCover_desc {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    ∃! d : H n ⟶ Y, orderedDivisorCover f e n ≫ d = s :=
  ⟨orderedDivisorCoverDesc f e s hs, orderedDivisorCover_comp_orderedDivisorCoverDesc f e s hs,
    fun _ hd ↦ orderedDivisorCover_hom_ext f e
      (hd.trans (orderedDivisorCover_comp_orderedDivisorCoverDesc f e s hs).symm)⟩

end Curve

end

end TauCeti.AlgebraicGeometry
