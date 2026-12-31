/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.Cover
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.SymmetricPower
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.AlgebraicGeometry.Limits.SmoothCurveFiberPower
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Fintype.Perm
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Sections
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The symmetric power as the scheme of effective divisors

For a proper smooth curve over a reduced locally Noetherian base,
the scheme representing degree-`n` effective divisors is the invariant quotient of the
ordered power by coordinate permutations. The ordered divisor map is the quotient projection
under this identification. In particular, permutation-invariant morphisms descend along
that map to arbitrary targets over the base.
In particular, products of the values of a morphism to a commutative monoid object descend.

## References

* The Stacks Project, Tag 0B9I, moduli of divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section GenericPoints

variable {X S : Scheme.{u}} (f : X ⟶ S)

private theorem genericPermutation_injective [IsLocallyNoetherian S] [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] {n : ℕ}
    (x : genericPoints (tensorPow (Over.mk f) n).left) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      (tensorPow (Over.mk f) n).left.fromSpecResidueField x ≫
        (tensorPow.perm (Over.mk f) σ).left) := by
  intro σ τ h
  let P := (tensorPow (Over.mk f) n).left
  let η := P.fromSpecResidueField x
  have hr : Set.range η ⊆ Set.range (distinctFiberPower.ι f n) := by
    simp only [η, Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
    rw [distinctFiberPower.range_ι f n]
    exact genericPoints_subset_distinctFiberPowerOpens f n x.property
  let g := IsOpenImmersion.lift (distinctFiberPower.ι f n) η hr
  have hg : g ≫ distinctFiberPower.ι f n = η := IsOpenImmersion.lift_fac _ _ _
  have heq : g ≫ (distinctFiberPower.permAction f n σ⁻¹).asIso.hom =
      g ≫ (distinctFiberPower.permAction f n τ⁻¹).asIso.hom := by
    apply (cancel_mono (distinctFiberPower.ι f n)).mp
    simp only [Category.assoc, distinctFiberPower.permAction_comp_ι]
    simpa only [← Category.assoc, hg, tensorPowPermAction_asIso_hom, inv_inv] using h
  by_contra hne
  have hρ : τ * σ⁻¹ ≠ 1 := fun e ↦ hne (mul_inv_eq_one.mp e).symm
  have hfix : g ≫ (distinctFiberPower.permAction f n (τ * σ⁻¹)).asIso.hom = g := by
    simpa only [map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc, map_inv,
      Aut.inv_asIso, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun h ↦ h ≫ (distinctFiberPower.permAction f n τ).asIso.hom) heq
  exact (distinctFiberPower.isEmpty_of_comp_permAction_eq f n hρ g hfix).false
    (IsLocalRing.closedPoint _)

end GenericPoints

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

variable {X S : Scheme.{u}} [IsReduced S] [IsLocallyNoetherian S] (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))
  {n : ℕ}

local instance instSmoothSymmetricPower : Smooth f := SmoothOfRelativeDimension.smooth 1 f

omit [IsReduced S] [IsLocallyNoetherian S] in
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

omit [IsReduced S] [IsLocallyNoetherian S] in
private theorem kernelPair_comp_structureMap
    {Y : Over S} (s : tensorPow (Over.mk f) n ⟶ Y) :
    pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫
        s.left ≫ Y.hom =
      pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫
        s.left ≫ Y.hom := by
  rw [Over.w, ← Over.w (orderedDivisorCover f e n)]
  exact pullback.condition_assoc (H n).hom

omit [IsReduced S] [IsLocallyNoetherian S] in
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

/-- A symmetric morphism from the ordered power of a smooth proper curve to a
separated scheme coequalizes the full ordered-divisor kernel pair. -/
private theorem orderedDivisorCover_kernelPair_comp_eq_of_forall_perm_comp_eq
    {Y : Over S} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left =
      pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left := by
  let P := (tensorPow (Over.mk f) n).left
  let η := P.fromGenericPointScheme
  have : IsLocallyNoetherian P :=
    inferInstanceAs (IsLocallyNoetherian (tensorPow (Over.mk f) n).left)
  have hReduced : AlgebraicGeometry.IsReduced P := isReduced_tensorPow_left f n
  let q := (orderedDivisorCover f e n).left
  let a := pullback.fst q q
  let b := pullback.snd q q
  have hw : (a ≫ s.left) ≫ Y.hom = (b ≫ s.left) ≫ Y.hom := by
    simpa only [Category.assoc] using kernelPair_comp_structureMap f e s
  have : QuasiCompact η := Scheme.quasiCompact_fromGenericPointScheme
    (tensorPow (Over.mk f) n).left
  have hDominant : IsDominant η := inferInstanceAs (IsDominant P.fromGenericPointScheme)
  have : IsSchemeTheoreticallyDominant η :=
    @IsSchemeTheoreticallyDominant.of_isDominant _ P η hDominant hReduced
  have : Flat a := inferInstanceAs (Flat (pullback.fst q q))
  apply ext_of_isSchemeTheoreticallyDominant (pullback.fst a η) Y.hom hw
  -- On each summand, the base-changed kernel pair has the full set of permutation sections.
  let U := sigmaOpenCover (fun x : genericPoints P ↦ Spec (P.residueField x))
  refine (Scheme.Pullback.openCoverOfRight U a η).hom_ext _ _ fun x ↦ ?_
  let i : genericPoints P := x
  let ηi : Spec (P.residueField i) ⟶ P := U.f i ≫ η
  have hηi : ηi = P.fromSpecResidueField i := by
    simp only [ηi, U, η, sigmaOpenCover_f, Scheme.ι_fromGenericPointScheme]
  have hηi' : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      ηi ≫ (tensorPow.perm (Over.mk f) σ).left) := by
    rw [hηi]
    exact genericPermutation_injective f i
  have heq := kernelPair_comp_eq_after_baseChange f e ηi hηi' s hs
  have hproj : (Scheme.Pullback.openCoverOfRight U a η).f x ≫ pullback.fst a η =
      pullback.fst a ηi := by
    exact (congrArg (fun k ↦ k ≫ pullback.fst a η)
      (Scheme.Pullback.openCoverOfRight_f U a η i)).trans
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
  rw [reassoc_of% hproj, reassoc_of% hproj]
  exact heq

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

variable [IsReduced S] [IsLocallyNoetherian S]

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

/-- Over a reduced locally Noetherian base, the symmetric power of a proper smooth
curve is canonically isomorphic to the scheme `H n` representing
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

section OrderedProduct

open scoped CategoryTheory.MonObj

variable {n} in
/-- The product of the values of a morphism to a commutative monoid object descends
uniquely from ordered tuples to effective divisors. -/
theorem existsUnique_orderedDivisorCover_comp_eq_prod {Y : Over S} [MonObj Y] [IsCommMonObj Y]
    (a : Over.mk f ⟶ Y) :
    ∃! b : H n ⟶ Y, orderedDivisorCover f e n ≫ b =
      ∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ a :=
  existsUnique_orderedDivisorCover_desc f e _ (fun σ ↦
    (MonObj.comp_prod (tensorPow.perm (Over.mk f) σ) Finset.univ
      (fun i ↦ tensorPow.π (Over.mk f) n i ≫ a)).trans
      ((Finset.prod_congr rfl fun i _ ↦ tensorPow.perm_comp_π_assoc (Over.mk f) σ i a).trans
        (Equiv.prod_comp σ (fun i ↦ tensorPow.π (Over.mk f) n i ≫ a))))

end OrderedProduct

end Curve

end

end TauCeti.AlgebraicGeometry
