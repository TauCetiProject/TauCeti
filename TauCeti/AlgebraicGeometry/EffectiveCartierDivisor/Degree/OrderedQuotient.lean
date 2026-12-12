/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.OrderedCover
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.EpiMono
import Mathlib.Data.Fintype.Perm
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Affine
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.RingTheory.TotallySplit

/-!
# Symmetric descent along ordered divisor covers

For a smooth proper geometrically integral curve over a field, the generic fibre of the first
projection of the ordered-cover kernel pair consists of the permutation graphs. A symmetric
morphism from the ordered power to a separated scheme descends uniquely to the divisor scheme.

## References

* The Stacks Project, Tag 0B9I, moduli of divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Permutations

variable {S : Scheme.{u}} {X : Over S} {n : ℕ}

/-- Permute the coordinates of an ordered power. The new coordinate at `i` is the old one
at `σ i`. -/
def orderedPowerPerm (σ : Equiv.Perm (Fin n)) :
    tensorPow X n ⟶ tensorPow X n :=
  tensorPow.lift n fun i ↦ tensorPow.π X n (σ i)

/-- The coordinate formula for a permutation of an ordered power. -/
@[reassoc (attr := simp)]
theorem orderedPowerPerm_comp_π (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    orderedPowerPerm (X := X) σ ≫ tensorPow.π X n i = tensorPow.π X n (σ i) :=
  tensorPow.lift_comp_π _ _ _

end Permutations

section OrderedCover

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))
  {n : ℕ}

/-- Permuting a tuple leaves the product of its graph ideals unchanged. -/
@[reassoc (attr := simp)]
theorem orderedPowerPerm_comp_orderedDivisorCover (σ : Equiv.Perm (Fin n)) :
    orderedPowerPerm σ ≫ orderedDivisorCover f e n = orderedDivisorCover f e n := by
  apply (e n).homEquiv.injective
  apply Subtype.ext
  rw [orderedPowerPerm, homEquiv_lift_comp_orderedDivisorCover_val]
  conv_rhs => rw [← Category.id_comp (orderedDivisorCover f e n), ← tensorPow.lift_π,
    homEquiv_lift_comp_orderedDivisorCover_val]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- The graph of a coordinate permutation in the kernel pair of the cover. -/
def orderedDivisorPermutationGraph (σ : Equiv.Perm (Fin n)) :
    (tensorPow (Over.mk f) n).left ⟶
      pullback (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left :=
  pullback.lift (𝟙 _) (orderedPowerPerm σ).left (by
    rw [Category.id_comp, ← Over.comp_left, orderedPowerPerm_comp_orderedDivisorCover])

/-- The first projection of a permutation graph is the identity. -/
@[reassoc (attr := simp)]
theorem orderedDivisorPermutationGraph_fst (σ : Equiv.Perm (Fin n)) :
    orderedDivisorPermutationGraph f e σ ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The second projection of a permutation graph is the coordinate permutation. -/
@[reassoc (attr := simp)]
theorem orderedDivisorPermutationGraph_snd (σ : Equiv.Perm (Fin n)) :
    orderedDivisorPermutationGraph f e σ ≫ pullback.snd _ _ =
      (orderedPowerPerm (X := Over.mk f) σ).left :=
  pullback.lift_snd _ _ _

private def permutationPoint {T : Scheme.{u}}
    (η : T ⟶ (tensorPow (Over.mk f) n).left) (σ : Equiv.Perm (Fin n)) :
    let q := (orderedDivisorCover f e n).left
    𝟙_ (Over T) ⟶ Over.mk (pullback.snd (pullback.fst q q) η) :=
  Over.homMk
    (pullback.lift (η ≫ orderedDivisorPermutationGraph f e σ) (𝟙 _) (by
      rw [Category.id_comp, Category.assoc, orderedDivisorPermutationGraph_fst, Category.comp_id]))
    (pullback.lift_snd _ _ _)

private theorem permutationPoint_fst {T : Scheme.{u}} (η : T ⟶ (tensorPow (Over.mk f) n).left)
    (σ : Equiv.Perm (Fin n)) :
    let q := (orderedDivisorCover f e n).left
    (permutationPoint f e η σ).left ≫ pullback.fst (pullback.fst q q) η =
      η ≫ orderedDivisorPermutationGraph f e σ :=
  pullback.lift_fst _ _ _

end OrderedCover

section FiniteSections

variable {K : Type u} [Field K] {X Y S : Scheme.{u}}

/-- Rational sections of a finite scheme over a field determine morphisms into a separated
scheme when the number of the given sections equals the degree. -/
private theorem hom_ext_of_finrank_eq_card_sections (f : X ⟶ Spec (.of K)) [IsFinite f]
    {ι : Type*} [Fintype ι] (x : ι → (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f))
    (hx : Function.Injective x) (p : Spec (.of K)) (hrank : f.finrank p = Fintype.card ι)
    (q : Y ⟶ S) [IsSeparated q] {a b : X ⟶ Y} (hw : a ≫ q = b ≫ q)
    (h : ∀ i, (x i).left ≫ a = (x i).left ≫ b) : a = b := by
  classical
  have : IsAffine X := isAffine_of_isAffineHom f
  let : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have hf : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := rfl
  have : Module.Finite K Γ(X, ⊤) := f.moduleFinite_appTop hf
  let := Finite.algHom K Γ(X, ⊤) K
  let ψ := f.pointsEquivAlgHom hf ∘ x
  have hψ : Function.Injective ψ := (f.pointsEquivAlgHom hf).injective.comp hx
  have hdim : Module.finrank K Γ(X, ⊤) = Nat.card ι := by
    rw [← f.finrank_eq_finrank_of_field hf p, hrank, Nat.card_eq_fintype_card]
  have : Algebra.IsFiniteSplit K Γ(X, ⊤) :=
    .of_finrank_le_card_algHom (hdim.trans_le (Nat.card_le_card_of_injective ψ hψ))
  have hc : Nat.card (Γ(X, ⊤) →ₐ[K] K) = Nat.card ι :=
    Algebra.IsFiniteSplit.card_algHom_eq_finrank.trans hdim
  let := Fintype.ofFinite (Γ(X, ⊤) →ₐ[K] K)
  let v : ι ≃ (Γ(X, ⊤) →ₐ[K] K) := Fintype.equivOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using hc.symm)
  have hs : Function.Surjective ψ :=
    (Finite.surjective_of_injective (hψ.comp v.symm.injective)).of_comp
  apply (cancel_epi X.isoSpec.inv).mp
  have hw' : (X.isoSpec.inv ≫ a) ≫ q = (X.isoSpec.inv ≫ b) ≫ q := by
    rw [Category.assoc, Category.assoc, hw]
  refine ext_of_isSeparated_of_jointly_injective q hw'
    (fun i ↦ CommRingCat.ofHom (ψ i).toRingHom) (fun r hr ↦ ?_) ?_
  · apply (Algebra.IsFiniteSplit.pi_id_bijective (K := K) (A := Γ(X, ⊤))).injective
    funext χ
    obtain ⟨i, rfl⟩ := hs χ
    exact (hr i).trans (map_zero (ψ i)).symm
  · intro i
    have hi : ((f.pointsEquivAlgHom hf).symm (ψ i)).left = (x i).left :=
      congrArg (fun a ↦ a.left) ((f.pointsEquivAlgHom hf).symm_apply_apply (x i))
    have hχ : Spec.map (CommRingCat.ofHom (ψ i).toRingHom) ≫ X.isoSpec.inv = (x i).left :=
      (f.pointsEquivAlgHom_symm_apply_left hf (ψ i)).symm.trans hi
    simpa only [← Category.assoc, hχ] using h i

end FiniteSections

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {H : ℕ → Over (Spec (.of k))}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))
  {n : ℕ}

private theorem orderedPower_integral_noetherian (n : ℕ) :
    IsIntegral (tensorPow (Over.mk f) n).left ∧
      IsLocallyNoetherian (tensorPow (Over.mk f) n).left := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  induction n with
  | zero => exact ⟨inferInstanceAs (IsIntegral (Spec (.of k))),
      inferInstanceAs (IsLocallyNoetherian (Spec (.of k)))⟩
  | succ n ih =>
    let P := tensorPow (Over.mk f) n
    let : IsIntegral P.left := ih.1
    let : IsLocallyNoetherian P.left := ih.2
    have : Flat f := inferInstance
    have : UniversallyOpen f := inferInstance
    exact ⟨GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.snd f P.hom),
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f P.hom)⟩

omit [IsProper f] in
private theorem curve_fst_ne_snd : pullback.fst f f ≠ pullback.snd f f := by
  intro h
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Mono f := (mono_iff_fst_eq_snd (pullback.isLimit f f)).mpr h
  have : IsOpenImmersion f := .of_flat_of_mono f
  have : IsIso f := (isIso_iff_isOpenImmersion_and_surjective f).2 ⟨‹_›, inferInstance⟩
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 1)
  have hzero := topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 0)
  exact zero_ne_one (hzero.symm.trans hd)

omit [IsProper f] in
private theorem orderedPower_π_injective :
    Function.Injective (tensorPow.π (Over.mk f) n) := by
  classical
  intro i j hij
  by_contra hne
  let Z := Over.mk f
  let a : Z ⊗ Z ⟶ tensorPow Z n :=
    tensorPow.lift n (fun l ↦ if l = i then fst Z Z else snd Z Z)
  have hc : fst Z Z = snd Z Z := by
    simpa [a, Ne.symm hne] using congrArg (fun g ↦ a ≫ g) hij
  exact curve_fst_ne_snd f (congrArg (fun g ↦ g.left) hc)

private theorem orderedPowerPerm_generic_injective :
    letI := (orderedPower_integral_noetherian f n).1
    let P := (tensorPow (Over.mk f) n).left
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      P.fromSpecStalk (genericPoint P) ≫ (orderedPowerPerm (X := Over.mk f) σ).left) := by
  dsimp only
  have := (orderedPower_integral_noetherian f n).1
  intro σ τ h
  apply Equiv.ext
  intro i
  have he : orderedPowerPerm (X := Over.mk f) σ = orderedPowerPerm τ := by
    apply Over.OverMorphism.ext
    have : IsProper (tensorPow (Over.mk f) n).hom :=
      @isProper_tensorPow_hom _ (Over.mk f) ‹IsProper f› n
    exact ext_of_isDominant_of_isSeparated (tensorPow (Over.mk f) n).hom
      ((Over.w _).trans (Over.w _).symm) _ h
  apply orderedPower_π_injective f
  simpa using congrArg (fun a ↦ a ≫ tensorPow.π (Over.mk f) n i) he

omit [GeometricallyIntegral f] in
private theorem permutationPoint_injective {T : Scheme.{u}}
    (η : T ⟶ (tensorPow (Over.mk f) n).left)
    (hη : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      η ≫ (orderedPowerPerm (X := Over.mk f) σ).left)) :
    Function.Injective (permutationPoint f e η) := by
  let q := (orderedDivisorCover f e n).left
  have hproj (σ : Equiv.Perm (Fin n)) :
      ((permutationPoint f e η σ).left ≫ pullback.fst (pullback.fst q q) η) ≫ pullback.snd q q =
        η ≫ (orderedPowerPerm σ).left := by
    rw [permutationPoint_fst, Category.assoc, orderedDivisorPermutationGraph_snd]
  intro σ τ h
  apply hη
  dsimp only
  rw [← hproj σ, h, hproj τ]

omit [GeometricallyIntegral f] in
private theorem kernelPair_comp_structureMap
    {Y : Over (Spec (.of k))} (s : tensorPow (Over.mk f) n ⟶ Y) :
    let q := (orderedDivisorCover f e n).left
    pullback.fst q q ≫ s.left ≫ Y.hom = pullback.snd q q ≫ s.left ≫ Y.hom := by
  dsimp only
  rw [Over.w, ← Over.w (orderedDivisorCover f e n)]
  exact pullback.condition_assoc (H n).hom

omit [GeometricallyIntegral f] in
private theorem kernelPair_comp_eq_after_baseChange
    {K : Type u} [Field K] (η : Spec (.of K) ⟶ (tensorPow (Over.mk f) n).left)
    (hη : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      η ≫ (orderedPowerPerm (X := Over.mk f) σ).left))
    {Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, orderedPowerPerm σ ≫ s = s) :
    let q := (orderedDivisorCover f e n).left
    pullback.fst (pullback.fst q q) η ≫ pullback.fst q q ≫ s.left =
      pullback.fst (pullback.fst q q) η ≫ pullback.snd q q ≫ s.left := by
  let q := (orderedDivisorCover f e n).left
  let a := pullback.fst q q
  let b := pullback.snd q q
  let g := pullback.snd a η
  let p : Spec (.of K) := IsLocalRing.closedPoint _
  have : IsFinite g := inferInstanceAs (IsFinite (pullback.snd a η))
  dsimp only
  refine hom_ext_of_finrank_eq_card_sections g (permutationPoint f e η)
    (permutationPoint_injective f e η hη) p ?_ Y.hom ?_ fun σ ↦ ?_
  · rw [Fintype.card_perm, Fintype.card_fin]
    exact (Scheme.Hom.finrank_pullback_snd a η p).trans
      ((Scheme.Hom.finrank_pullback_fst q q (η p)).trans
        (finrank_orderedDivisorCover_left f e n _))
  · simpa only [Category.assoc] using
      congrArg (fun z ↦ pullback.fst a η ≫ z) (kernelPair_comp_structureMap f e s)
  · have h₁ : ((permutationPoint f e η σ).left ≫ pullback.fst a η) ≫ a = η := by
      rw [permutationPoint_fst, Category.assoc, orderedDivisorPermutationGraph_fst,
        Category.comp_id]
    have h₂ : ((permutationPoint f e η σ).left ≫ pullback.fst a η) ≫ b =
        η ≫ (orderedPowerPerm σ).left := by
      rw [permutationPoint_fst, Category.assoc, orderedDivisorPermutationGraph_snd]
    have hsym : η ≫ (orderedPowerPerm σ).left ≫ s.left = η ≫ s.left := by
      rw [← Over.comp_left, hs]
    have hf₁ := congrArg (fun z ↦ z ≫ s.left) h₁
    have hf₂ :
        (((permutationPoint f e η σ).left ≫ pullback.fst a η) ≫ b) ≫ s.left =
          η ≫ (orderedPowerPerm σ).left ≫ s.left := by
      simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ s.left) h₂
    have hcomp := hf₁.trans (hsym.symm.trans hf₂.symm)
    simpa only [Category.assoc] using hcomp

/-- A symmetric morphism from the ordered power of a smooth proper geometrically
integral curve to a separated scheme coequalizes the full ordered-divisor kernel pair. -/
theorem orderedDivisorCover_kernelPair_comp_eq_of_permutation
    {Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, orderedPowerPerm σ ≫ s = s) :
    pullback.fst (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left =
      pullback.snd (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left ≫ s.left := by
  let P := (tensorPow (Over.mk f) n).left
  let : IsIntegral P := (orderedPower_integral_noetherian f n).1
  let : IsLocallyNoetherian P := (orderedPower_integral_noetherian f n).2
  let η : Spec (.of P.functionField) ⟶ P := P.fromSpecStalk (genericPoint P)
  let q := (orderedDivisorCover f e n).left
  let a := pullback.fst q q
  let b := pullback.snd q q
  have hw : (a ≫ s.left) ≫ Y.hom = (b ≫ s.left) ≫ Y.hom := by
    simpa only [Category.assoc] using kernelPair_comp_structureMap f e s
  let : QuasiSeparatedSpace P := IsLocallyNoetherian.quasiSeparatedSpace
  let : QuasiCompact η := quasiCompact_of_compactSpace η
  let hred : IsReduced P := isReduced_of_isIntegral (X := P)
  let hdom : IsDominant η := isDominant_fromSpecStalk_genericPoint
  let : IsSchemeTheoreticallyDominant η :=
    @IsSchemeTheoreticallyDominant.of_isDominant _ P η hdom hred
  have : Flat a := inferInstanceAs (Flat (pullback.fst q q))
  exact ext_of_isSchemeTheoreticallyDominant (pullback.fst a η) Y.hom hw
    (kernelPair_comp_eq_after_baseChange f e η (orderedPowerPerm_generic_injective f) s hs)

/-- A permutation-invariant morphism into a separated scheme descends uniquely from ordered
tuples to effective divisors. -/
theorem existsUnique_orderedDivisorCover_desc
    {Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, orderedPowerPerm σ ≫ s = s) :
    ∃! d : H n ⟶ Y, orderedDivisorCover f e n ≫ d = s := by
  let q := orderedDivisorCover f e n
  have : EffectiveEpi q.left := inferInstanceAs (EffectiveEpi (orderedDivisorCover f e n).left)
  have hk : pullback.fst q.left q.left ≫ s.left = pullback.snd q.left q.left ≫ s.left :=
    orderedDivisorCover_kernelPair_comp_eq_of_permutation f e s hs
  have hcompat {T : Over (Spec (.of k))} (a b : T ⟶ tensorPow (Over.mk f) n)
      (hab : a ≫ q = b ≫ q) : a ≫ s = b ≫ s := by
    have h : a.left ≫ q.left = b.left ≫ q.left := congrArg (fun c ↦ c.left) hab
    let l := pullback.lift a.left b.left h
    have hh := congrArg (fun p ↦ l ≫ p) hk
    have h₁ : l ≫ pullback.fst q.left q.left = a.left := pullback.lift_fst _ _ _
    have h₂ : l ≫ pullback.snd q.left q.left = b.left := pullback.lift_snd _ _ _
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, ← Category.assoc, h₁, h₂] using hh
  let d := EffectiveEpi.desc q s hcompat
  have hd : q ≫ d = s := EffectiveEpi.fac q s hcompat
  exact ⟨d, hd, fun d' hd' ↦ (cancel_epi q).mp (hd'.trans hd.symm)⟩

end Curve

end

end TauCeti.AlgebraicGeometry
