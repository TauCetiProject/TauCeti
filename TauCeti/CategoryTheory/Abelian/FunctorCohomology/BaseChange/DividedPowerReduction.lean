/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.Logic.Function.BijectiveUpTo
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope

import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Algebra.Category.CommAlgCat.BaseChange

/-!
# Flat base change for functors of points modulo divided powers

For a natural number `p` and a commutative ring `S`, let `CompleteTorsionFreeAlg p S` be the full
subcategory of `CommAlgCat S` consisting of `p`-adically complete, `p`-torsion-free `S`-algebras
(those `B` satisfying `IsAdicComplete (Ideal.span {(p : B)}) B` and `IsSMulRegular B (p : B)`).
Sending `B` to the quotient `B ⧸ factorialDvdPowIdeal B` modulo the ideal `𝔡(B)` of elements with
divided powers (`TauCeti.factorialDvdPowIdeal`) defines a functor
`factorialDvdPowQuotient p S : CompleteTorsionFreeAlg p S ⥤ CommAlgCat (S ⧸ 𝔡(S))`, and composing
with restriction of scalars along a ring map `r : R →+* S ⧸ 𝔡(S)` gives
`factorialDvdPowReduction p r : CompleteTorsionFreeAlg p S ⥤ CommAlgCat R`.

We prove:

* `CategoryTheory.Functor.bijectiveUpTo_extBaseChange_X₃_of_shortExact`: the stepwise four-lemma
  for `extBaseChange` on short exact sequences in `C ⥤ AddCommGrpCat`.
* `CategoryTheory.Functor.hasFlatBaseChange_free_of_witnessed`: Čech descent for
  `HasFlatBaseChange` along a relation `R : Subfunctor (V ⊗ L)` for which every point of `V` admits
  a witness in `L`: if the free abelian functors on `Witnessed.functor R (m + 1)` have flat base
  change for all `m`, then so does `V ⋙ AddCommGrpCat.free`.
* `CategoryTheory.Functor.hasFlatBaseChange_free_factorialDvdPowQuotient_coyoneda`: for `[NeZero p]`
  and any `G : CommAlgCat (S ⧸ 𝔡(S))`, the free abelian functor on
  `B ↦ Hom_{S/𝔡(S)}(G, B ⧸ 𝔡(B))` has flat base change. The proof applies Čech descent to the
  relation of choosing elementwise lifts `G → B`; its `(m + 1)`-witness functor is corepresentable
  by the completed divided power envelope `TauCeti.completedPDEnvelope p` of the kernel of
  `MvPolynomial (Fin (m + 1) × G) S →+* G`.
* `CategoryTheory.Functor.hasFlatBaseChange_free_factorialDvdPowReduction`: for any functor
  `V : CommAlgCat R ⥤ Type (max u w)` whose free abelian functor belongs to every closed class
  containing the free abelian functors of all corepresentables (in particular, any charting
  subfunctor built from affine charts), the free abelian functor on
  `B ↦ V(B ⧸ 𝔡(B))` on `CompleteTorsionFreeAlg p S` has flat base change.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.cech_descent_step`,
`New.Variety.Devissage.allBijective_freeAb_range_of_cech`) and
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
(`New.Variety.HasFlatBaseChange.pdReduction_reprBy`,
`New.Variety.hasFlatBaseChange_freeAb_pdReduction_of_isCharting`).
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory TensorProduct TauCeti TauCeti.Abelian

universe t w v u

namespace CategoryTheory.Functor

section CechDescent

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- Stepwise four-lemma for `extBaseChange` on a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in
`C ⥤ AddCommGrpCat`: `r + 1` conditions of `BijectiveUpTo` on `X₂` and `r` on `X₁` yield `r + 1`
conditions on `X₃`. -/
theorem bijectiveUpTo_extBaseChange_X₃_of_shortExact
    {R : Type w} [CommRing R] (M : Type w) [AddCommGroup M] [Module R M] [Module.Flat R M]
    (Φ : C ⥤ ModuleCat.{w} R) {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} (hS : S.ShortExact)
    {r : ℕ}
    (h₂ : BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₂ Φ n : _ → _)) (r + 1))
    (h₁ : BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₁ Φ n : _ → _)) r) :
    BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₃ Φ n : _ → _)) (r + 1) := by
  have := hS.epi_g
  let ρ := moduleScalarAction Φ
  let σ := moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))
  have hc {P P' : C ⥤ AddCommGrpCat.{w}} {m k k' : ℕ} (α : Ext P P' m) (h : m + k = k') :
      (ExtWithAction.precompLinearMap σ α h).toAddMonoidHom.comp
          (extBaseChange.{t} M P' Φ k).toAddMonoidHom =
        (extBaseChange.{t} M P Φ k').toAddMonoidHom.comp
          ((ExtWithAction.precompLinearMap ρ α h).lTensor M).toAddMonoidHom :=
    (congrArg LinearMap.toAddMonoidHom (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)).symm
  rw [bijectiveUpTo_def]; intro n
  open Module.Flat in
  cases n with
  | zero =>
    have hinj {A : Type w} [CommRing A] {G : C ⥤ AddCommGrpCat.{w}} (τ : A →+* End G) :
        Function.Injective (ExtWithAction.precompLinearMap τ (Ext.mk₀ S.g) (zero_add 0)) :=
      fun x y hxy ↦ (ExtWithAction.toExt τ).injective <|
        Ext.precomp_mk₀_injective_of_epi G S.g <| by
          simpa [ExtWithAction.toExt_precompLinearMap] using congrArg (ExtWithAction.toExt τ) hxy
    refine ⟨fun hn ↦ Function.Injective.of_comp (f := ExtWithAction.precompLinearMap σ
        (Ext.mk₀ S.g) (zero_add 0)) ?_,
      fun hn ↦ AddMonoidHom.surjective_of_surjective_of_injective_of_left_exact
        (hc₁ := hc (Ext.mk₀ S.g) (zero_add 0)) (hc₂ := hc (Ext.mk₀ S.f) (zero_add 0))
        (hf₁ := lTensor_exact M (ExtWithAction.exact_precompLinearMap_mk₀_g_f ρ hS 0))
        (hg₁ := ExtWithAction.exact_precompLinearMap_mk₀_g_f σ hS 0)
        (hi₂ := h₂.surjective hn) (hi₃ := h₁.injective (by omega)) (hg₀ := hinj σ)⟩
    have hcomp : Function.Injective ((ExtWithAction.precompLinearMap σ (Ext.mk₀ S.g)
        (zero_add 0)).toAddMonoidHom.comp (extBaseChange.{t} M S.X₃ Φ 0).toAddMonoidHom) := by
      rw [hc (Ext.mk₀ S.g) (zero_add 0)]
      exact (h₂.injective hn).comp (lTensor_preserves_injective_linearMap _ (hinj ρ))
    exact hcomp
  | succ n =>
    refine ⟨fun hn ↦ AddMonoidHom.injective_of_surjective_of_injective_of_injective
      (hc₁ := hc (Ext.mk₀ S.f) (zero_add n)) (hc₂ := hc hS.extClass (add_comm 1 n))
      (hc₃ := hc (Ext.mk₀ S.g) (zero_add (n + 1)))
      (hf₁ := lTensor_exact M (ExtWithAction.exact_precompLinearMap_mk₀_f_extClass ρ hS n))
      (hf₂ := lTensor_exact M (ExtWithAction.exact_precompLinearMap_extClass_mk₀_g ρ hS n))
      (hg₁ := ExtWithAction.exact_precompLinearMap_mk₀_f_extClass σ hS n)
      (hi₁ := h₂.surjective (by omega)) (hi₂ := h₁.injective (by omega)) (hi₄ := h₂.injective hn),
      fun hn ↦ AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      (hc₁ := hc hS.extClass (add_comm 1 n)) (hc₂ := hc (Ext.mk₀ S.g) (zero_add (n + 1)))
      (hc₃ := hc (Ext.mk₀ S.f) (zero_add (n + 1)))
      (hf₂ := lTensor_exact M (ExtWithAction.exact_precompLinearMap_mk₀_g_f ρ hS (n + 1)))
      (hg₁ := ExtWithAction.exact_precompLinearMap_extClass_mk₀_g σ hS n)
      (hg₂ := ExtWithAction.exact_precompLinearMap_mk₀_g_f σ hS (n + 1))
      (hi₁ := h₁.surjective (by omega)) (hi₃ := h₂.surjective hn) (hi₄ := h₁.injective (by omega))⟩

/-- **Čech descent for `HasFlatBaseChange`.** Let `R : Subfunctor (V ⊗ L)` be a relation such that
every point of `V` admits a witness in `L`. If the free abelian functor on `Witnessed.functor R
(m + 1)` has flat base change for every `m : ℕ`, then `V ⋙ AddCommGrpCat.free` has flat base
change. -/
theorem hasFlatBaseChange_free_of_witnessed {V L : C ⥤ Type w} (R : Subfunctor (V ⊗ L))
    (hR : ∀ (A : C) (v : V.obj A), ∃ l : L.obj A, (v, l) ∈ R.obj A)
    (hW : ∀ m : ℕ, HasFlatBaseChange.{t} (Witnessed.functor R (m + 1) ⋙ AddCommGrpCat.free)) :
    HasFlatBaseChange.{t} (V ⋙ AddCommGrpCat.free) := by
  have hzero : cokernel.π (Witnessed.boundary R 0) = 0 := by
    ext A : 2
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift.symm.injective
    funext t
    exact (Witnessed.cokernel_π_boundary_zero_of_exists (R := R) (hR A t.val.fst))
  have hiso0 : IsIso (Witnessed.boundaryFromCoker R 0) :=
    (Witnessed.shortExact_boundaryFromCoker (R := R) 0).isIso_f_iff.mpr
      (IsZero.of_epi_eq_zero (cokernel.π (Witnessed.boundary R 0)) hzero)
  have e0 : cokernel (Witnessed.boundary R 1) ≅ V ⋙ AddCommGrpCat.free :=
    asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free
  refine HasFlatBaseChange.of_iso.{t} e0
    ((hasFlatBaseChange_iff.{t} _).mpr fun S _ M _ _ _ Φ n ↦ ?_)
  have hcok (r : ℕ) : ∀ m : ℕ,
      BijectiveUpTo (fun k ↦ (extBaseChange.{t} M (cokernel (Witnessed.boundary R (m + 1))) Φ k :
        _ → _)) r := by
    induction r with
    | zero => exact fun _ ↦ bijectiveUpTo_zero _
    | succ r ih =>
      intro m
      refine bijectiveUpTo_extBaseChange_X₃_of_shortExact.{t} M Φ
        (Witnessed.shortExact_boundaryFromCoker (R := R) (m + 1)) ?_ (ih (m + 1))
      exact forall_bijective_iff_forall_bijectiveUpTo.mp ((hW m).bijective S M Φ) (r + 1)
  exact (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ hcok r 0) n

end CechDescent

section DividedPowerReduction

/-- The full subcategory of `CommAlgCat.{u} S` consisting of `p`-adically complete,
`p`-torsion-free `S`-algebras. -/
abbrev CompleteTorsionFreeAlg (p : ℕ) (S : Type u) [CommRing S] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun B : CommAlgCat.{u} S ↦
    IsAdicComplete (Ideal.span {(p : B)}) B ∧ IsSMulRegular B (p : B)

instance (p : ℕ) {S : Type u} [CommRing S] (B : CompleteTorsionFreeAlg p S) :
    IsAdicComplete (Ideal.span {(p : B.obj)}) B.obj :=
  B.property.left

/-- Every object of `CompleteTorsionFreeAlg p S` is `p`-torsion-free. -/
theorem isSMulRegular_completeTorsionFreeAlg (p : ℕ) {S : Type u} [CommRing S]
    (B : CompleteTorsionFreeAlg p S) : IsSMulRegular B.obj (p : B.obj) :=
  B.property.right

/-- The quotient `B ⧸ factorialDvdPowIdeal B` as an `S ⧸ factorialDvdPowIdeal S`-algebra,
functorial on `CompleteTorsionFreeAlg p S`. -/
@[expose] noncomputable def factorialDvdPowQuotient (p : ℕ) (S : Type u) [CommRing S] :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S) where
  obj B :=
    @CommAlgCat.of (S ⧸ factorialDvdPowIdeal S) _ (B.obj ⧸ factorialDvdPowIdeal B.obj) _
      (Ideal.quotientMap (factorialDvdPowIdeal B.obj) (algebraMap S B.obj)
        (factorialDvdPowIdeal_le_comap (algebraMap S B.obj))).toAlgebra
  map {B B'} f :=
    letI : Algebra (S ⧸ factorialDvdPowIdeal S) (B.obj ⧸ factorialDvdPowIdeal B.obj) :=
      (Ideal.quotientMap (factorialDvdPowIdeal B.obj) (algebraMap S B.obj)
        (factorialDvdPowIdeal_le_comap (algebraMap S B.obj))).toAlgebra
    letI : Algebra (S ⧸ factorialDvdPowIdeal S) (B'.obj ⧸ factorialDvdPowIdeal B'.obj) :=
      (Ideal.quotientMap (factorialDvdPowIdeal B'.obj) (algebraMap S B'.obj)
        (factorialDvdPowIdeal_le_comap (algebraMap S B'.obj))).toAlgebra
    CommAlgCat.ofHom
      { toRingHom := Ideal.quotientMap (factorialDvdPowIdeal B'.obj) f.hom.hom.toRingHom
          (factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom)
        commutes' := fun c ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact congrArg (Ideal.Quotient.mk _) (f.hom.hom.commutes s) }
  map_id B := by
    let : Algebra (S ⧸ factorialDvdPowIdeal S) (B.obj ⧸ factorialDvdPowIdeal B.obj) :=
      (Ideal.quotientMap (factorialDvdPowIdeal B.obj) (algebraMap S B.obj)
        (factorialDvdPowIdeal_le_comap (algebraMap S B.obj))).toAlgebra
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp {X Y Z} f g := by
    let : Algebra (S ⧸ factorialDvdPowIdeal S) (X.obj ⧸ factorialDvdPowIdeal X.obj) :=
      (Ideal.quotientMap (factorialDvdPowIdeal X.obj) (algebraMap S X.obj)
        (factorialDvdPowIdeal_le_comap (algebraMap S X.obj))).toAlgebra
    let : Algebra (S ⧸ factorialDvdPowIdeal S) (Z.obj ⧸ factorialDvdPowIdeal Z.obj) :=
      (Ideal.quotientMap (factorialDvdPowIdeal Z.obj) (algebraMap S Z.obj)
        (factorialDvdPowIdeal_le_comap (algebraMap S Z.obj))).toAlgebra
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Reduction modulo `factorialDvdPowIdeal`, viewed as a functor into `CommAlgCat R` via a ring
homomorphism `r : R →+* S ⧸ factorialDvdPowIdeal S`. -/
noncomputable def factorialDvdPowReduction (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} R :=
  factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r

/-- The lift relation on `(factorialDvdPowQuotient p S ⋙ uliftCoyoneda.obj (op G)) ⊗ (B ↦ G → B)`
relating a homomorphism `G ⟶ B ⧸ 𝔡(B)` to an elementwise lift `G → B`. -/
def factorialDvdPowLiftRel (p : ℕ) {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) :
    Subfunctor
      ((factorialDvdPowQuotient p S ⋙ uliftCoyoneda.{w}.obj (Opposite.op G)) ⊗
        { obj := fun B ↦ ULift.{w} (G → B.obj)
          map := fun f ↦ TypeCat.ofHom fun l ↦ ⟨fun g ↦ f.hom.hom (l.down g)⟩ }) where
  obj B := { pair | ∀ g : G,
    Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) (pair.snd.down g) = pair.fst.down.hom g }
  map {B B'} f pair hpair g := by
    have hmk := Ideal.quotientMap_mk (I := factorialDvdPowIdeal B'.obj)
      (f := f.hom.hom.toRingHom) (H := factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom)
      (x := pair.snd.down g)
    exact hmk.symm.trans (congrArg _ (hpair g))

/-- Evaluation map `MvPolynomial (Fin (m + 1) × G) S →+* G` sending `X (i, g)` to `g`. -/
noncomputable def factorialDvdPowLiftEval {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    MvPolynomial (Fin (m + 1) × G) S →+* G :=
  MvPolynomial.eval₂Hom
    ((algebraMap (S ⧸ factorialDvdPowIdeal S) G).comp
      (Ideal.Quotient.mk (factorialDvdPowIdeal S)))
    _root_.Prod.snd

/-- The evaluation map `factorialDvdPowLiftEval G m` is surjective. -/
theorem factorialDvdPowLiftEval_surjective {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    Function.Surjective (factorialDvdPowLiftEval G m) :=
  fun g ↦ ⟨MvPolynomial.X (0, g), by simp [factorialDvdPowLiftEval]⟩

/-- The completed divided power envelope object in `CompleteTorsionFreeAlg p S` corepresenting
`Witnessed.functor (factorialDvdPowLiftRel p G) (m + 1)`. -/
@[expose] noncomputable def factorialDvdPowLiftEnvelope (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    CompleteTorsionFreeAlg p S :=
  ⟨CommAlgCat.of S (completedPDEnvelope p {f | factorialDvdPowLiftEval G m f = 0}),
    inferInstance, completedPDEnvelope.isSMulRegular_natCast⟩

/-- The universal witnessed point of `factorialDvdPowLiftRel p G` over
`factorialDvdPowLiftEnvelope p G m`. -/
noncomputable def factorialDvdPowLiftUniversal (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).obj
      (factorialDvdPowLiftEnvelope p G m) := by
  let π := factorialDvdPowLiftEval G m
  let hπ := factorialDvdPowLiftEval_surjective G m
  let J : Set (MvPolynomial (Fin (m + 1) × G) S) := {f | π f = 0}
  let E := factorialDvdPowLiftEnvelope p G m
  have hker : RingHom.ker π ≤ RingHom.ker ((Ideal.Quotient.mk (factorialDvdPowIdeal E.obj)).comp
      (completedPDEnvelope.of (p := p) (S := S) (J := J)).toRingHom) := fun f hf ↦ by
    have hmem : completedPDEnvelope.of (p := p) (S := S) (J := J) f ∈
        factorialDvdPowIdeal (completedPDEnvelope p J) := by
      rw [completedPDEnvelope.of_apply]
      exact completedPDEnvelope.algebraMap_mem_factorialDvdPowIdeal hf
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let yRing : G →+* E.obj ⧸ factorialDvdPowIdeal E.obj := π.liftOfSurjective hπ ⟨_, hker⟩
  have hyRing (x : MvPolynomial (Fin (m + 1) × G) S) :
      yRing (π x) = Ideal.Quotient.mk (factorialDvdPowIdeal E.obj)
        (completedPDEnvelope.of (p := p) (S := S) (J := J) x) :=
    π.liftOfSurjective_comp_apply hπ ⟨_, hker⟩ x
  letI : Algebra (S ⧸ factorialDvdPowIdeal S) (E.obj ⧸ factorialDvdPowIdeal E.obj) :=
    (Ideal.quotientMap (factorialDvdPowIdeal E.obj) (algebraMap S E.obj)
      (factorialDvdPowIdeal_le_comap (algebraMap S E.obj))).toAlgebra
  have hyAlg (c : S ⧸ factorialDvdPowIdeal S) :
      yRing (algebraMap (S ⧸ factorialDvdPowIdeal S) G c) =
        algebraMap (S ⧸ factorialDvdPowIdeal S) (E.obj ⧸ factorialDvdPowIdeal E.obj) c := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hC : π (MvPolynomial.C s) =
        algebraMap (S ⧸ factorialDvdPowIdeal S) G (Ideal.Quotient.mk _ s) := by
      simp [π, factorialDvdPowLiftEval]
    rw [← hC, hyRing, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  let y : G ⟶ (factorialDvdPowQuotient p S).obj E :=
    CommAlgCat.ofHom { toRingHom := yRing, commutes' := hyAlg }
  refine ⟨(⟨y⟩, fun i ↦ ⟨fun g ↦ completedPDEnvelope.of (p := p) (S := S) (J := J)
      (MvPolynomial.X (i, g))⟩), fun i g ↦ ?_⟩
  have hX : π (MvPolynomial.X (i, g)) = g := by simp [π, factorialDvdPowLiftEval]
  exact (hyRing (MvPolynomial.X (i, g))).symm.trans (congrArg yRing hX)

/-- The `i`-th witness of `factorialDvdPowLiftUniversal` sends `g` to the image of `X (i, g)` in
the completed divided power envelope. -/
@[simp]
theorem factorialDvdPowLiftUniversal_snd (p : ℕ) [NeZero p] {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) (i : Fin (m + 1)) (g : G) :
    ((factorialDvdPowLiftUniversal.{w} p G m).val.snd i).down g =
      completedPDEnvelope.of (p := p) (S := S) (MvPolynomial.X (i, g)) :=
  by rfl

/-- Evaluating the ring homomorphism component of `factorialDvdPowLiftUniversal` on
`factorialDvdPowLiftEval G m x` gives the class of `completedPDEnvelope.of x`. -/
@[simp]
theorem factorialDvdPowLiftUniversal_fst_eval (p : ℕ) [NeZero p] {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ)
    (x : MvPolynomial (Fin (m + 1) × G) S) :
    (factorialDvdPowLiftUniversal.{w} p G m).val.fst.down.hom (factorialDvdPowLiftEval G m x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal (factorialDvdPowLiftEnvelope p G m).obj)
        (completedPDEnvelope.of (p := p) (S := S) x) :=
  (factorialDvdPowLiftEval G m).liftOfSurjective_comp_apply
    (factorialDvdPowLiftEval_surjective G m) _ x

/-- For any witnessed point `e` over `B`, the polynomial evaluation `X (i, g) ↦ lift_i(g)` commutes
with reduction modulo `factorialDvdPowIdeal B` and `factorialDvdPowLiftEval G m`. -/
theorem factorialDvdPowLift_aeval_comp {p : ℕ} {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) {B : CompleteTorsionFreeAlg p S}
    (e : (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).obj B) :
    (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)).comp
        (MvPolynomial.aeval (R := S) fun q : Fin (m + 1) × G ↦
          (e.val.snd q.fst).down q.snd).toRingHom =
      e.val.fst.down.hom.toRingHom.comp (factorialDvdPowLiftEval G m) := by
  apply MvPolynomial.ringHom_ext
  · intro s
    have hL : ((Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)).comp
        (MvPolynomial.aeval (R := S) fun q : Fin (m + 1) × G ↦
          (e.val.snd q.fst).down q.snd).toRingHom) (MvPolynomial.C s) =
        Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) (algebraMap S B.obj s) :=
      congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_C _ s)
    have hR : (e.val.fst.down.hom.toRingHom.comp (factorialDvdPowLiftEval G m))
        (MvPolynomial.C s) =
        e.val.fst.down.hom (algebraMap (S ⧸ factorialDvdPowIdeal S) G (Ideal.Quotient.mk _ s)) :=
      congrArg e.val.fst.down.hom (MvPolynomial.eval₂Hom_C _ _ s)
    exact hL.trans ((e.val.fst.down.hom.commutes (Ideal.Quotient.mk _ s)).symm.trans hR.symm)
  · rintro ⟨i, g⟩
    have hL : ((Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)).comp
        (MvPolynomial.aeval (R := S) fun q : Fin (m + 1) × G ↦
          (e.val.snd q.fst).down q.snd).toRingHom) (MvPolynomial.X (i, g)) =
        Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) ((e.val.snd i).down g) :=
      congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X _ (i, g))
    have hR : (e.val.fst.down.hom.toRingHom.comp (factorialDvdPowLiftEval G m))
        (MvPolynomial.X (i, g)) = e.val.fst.down.hom g :=
      congrArg e.val.fst.down.hom (MvPolynomial.eval₂Hom_X' _ _ (i, g))
    exact hL.trans ((e.property i g).trans hR.symm)

/-- The `(m + 1)`-witness functor of `factorialDvdPowLiftRel` is corepresentable by
`factorialDvdPowLiftEnvelope p G m`. -/
theorem isCorepresentable_witnessed_factorialDvdPowLiftRel (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).IsCorepresentable := by
  let E := factorialDvdPowLiftEnvelope p G m
  let z := factorialDvdPowLiftUniversal.{w} p G m
  let F := Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)
  have hbij (B : CompleteTorsionFreeAlg p S) : Function.Bijective (fun f : E ⟶ B ↦ F.map f z) := by
    rw [Function.bijective_iff_existsUnique]; intro e
    let k : MvPolynomial (Fin (m + 1) × G) S →ₐ[S] B.obj :=
      MvPolynomial.aeval fun q : Fin (m + 1) × G ↦ (e.val.snd q.fst).down q.snd
    have hcomp := factorialDvdPowLift_aeval_comp.{w} G m e
    have hk_mem : ∀ f ∈ ({f | factorialDvdPowLiftEval G m f = 0} :
        Set (MvPolynomial (Fin (m + 1) × G) S)), k f ∈ factorialDvdPowIdeal B.obj := fun f hf ↦
      Ideal.Quotient.eq_zero_iff_mem.mp <|
        (congrArg (fun φ : MvPolynomial (Fin (m + 1) × G) S →+* _ ↦ φ f) hcomp).trans
          ((congrArg e.val.fst.down.hom hf).trans (map_zero _))
    obtain ⟨g, hg, hguniq⟩ := AlgHom.existsUnique_lift_completedPDEnvelope
      (isSMulRegular_completeTorsionFreeAlg p B) k hk_mem
    refine ⟨ObjectProperty.homMk (CommAlgCat.ofHom g), Subtype.ext (Prod.ext ?_ ?_), fun f hf ↦ ?_⟩
    · apply ULift.ext; apply CommAlgCat.hom_ext; apply AlgHom.ext; intro a
      obtain ⟨x, rfl⟩ := factorialDvdPowLiftEval_surjective G m a
      have hmap : ((F.map (ObjectProperty.homMk (CommAlgCat.ofHom g)) z).val.fst.down.hom)
          (factorialDvdPowLiftEval G m x) =
          Ideal.quotientMap (factorialDvdPowIdeal B.obj) g.toRingHom
            (factorialDvdPowIdeal_le_comap g.toRingHom)
            (z.val.fst.down.hom (factorialDvdPowLiftEval G m x)) := rfl
      refine hmap.trans ?_
      rw [factorialDvdPowLiftUniversal_fst_eval]
      exact (Ideal.quotientMap_mk (I := factorialDvdPowIdeal B.obj) (f := g.toRingHom)
        (H := factorialDvdPowIdeal_le_comap g.toRingHom)
        (x := completedPDEnvelope.of x)).trans <|
        (congrArg (Ideal.Quotient.mk _) (AlgHom.congr_fun hg x)).trans
          (congrArg (fun φ : MvPolynomial (Fin (m + 1) × G) S →+* _ ↦ φ x) hcomp)
    · funext i; apply ULift.ext; funext b
      have hmap : ((F.map (ObjectProperty.homMk (CommAlgCat.ofHom g)) z).val.snd i).down b =
          g ((z.val.snd i).down b) := rfl
      refine hmap.trans ?_
      rw [factorialDvdPowLiftUniversal_snd]
      exact (AlgHom.congr_fun hg (MvPolynomial.X (i, b))).trans (MvPolynomial.aeval_X _ (i, b))
    · apply ObjectProperty.hom_ext; apply CommAlgCat.hom_ext
      refine hguniq f.hom.hom (MvPolynomial.algHom_ext fun ⟨i, b⟩ ↦ ?_)
      have hi : f.hom.hom ((z.val.snd i).down b) = (e.val.snd i).down b :=
        congrArg (fun t : F.obj B ↦ (t.val.snd i).down b) hf
      rw [factorialDvdPowLiftUniversal_snd] at hi
      exact hi.trans (MvPolynomial.aeval_X
        (fun q : Fin (m + 1) × G ↦ (e.val.snd q.fst).down q.snd) (i, b)).symm
  exact ⟨E, ⟨{ homEquiv := fun {B} ↦ Equiv.ofBijective _ (hbij B)
               homEquiv_comp := fun f g ↦ by simp [F] }⟩⟩

/-- Flat base change for maps from an `S ⧸ factorialDvdPowIdeal S`-algebra `G` into reductions
modulo `factorialDvdPowIdeal` on `CompleteTorsionFreeAlg p S`. -/
theorem hasFlatBaseChange_free_factorialDvdPowQuotient_coyoneda (p : ℕ) [NeZero p]
    {S : Type u} [CommRing S] [HasExt.{t} (CompleteTorsionFreeAlg p S ⥤ AddCommGrpCat.{max u w})]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) :
    HasFlatBaseChange.{t}
      ((factorialDvdPowQuotient p S ⋙ uliftCoyoneda.{w}.obj (Opposite.op G)) ⋙
        AddCommGrpCat.free) := by
  refine hasFlatBaseChange_free_of_witnessed.{t} (factorialDvdPowLiftRel.{w} p G)
    (fun B y ↦ ⟨⟨fun g ↦ Quot.out (y.down.hom g)⟩, fun g ↦ Quot.out_eq (y.down.hom g)⟩)
    fun m ↦ ?_
  have := isCorepresentable_witnessed_factorialDvdPowLiftRel.{w} p G m
  exact hasFlatBaseChange_free.{t}

/-- **Flat base change for functors of points modulo divided powers.** Let `p` be a nonzero natural
number, `S` and `R` commutative rings, and `r : R →+* S ⧸ factorialDvdPowIdeal S`. For any functor
`V : CommAlgCat.{u} R ⥤ Type (max u w)` whose free abelian functor lies in every closed class
containing the free abelian point functors of all `R`-algebras (in particular, any charting
subfunctor built from affine charts), the free abelian functor on `B ↦ V(B ⧸ 𝔡(B))` on
`p`-complete `p`-torsion-free `S`-algebras has flat base change. -/
theorem hasFlatBaseChange_free_factorialDvdPowReduction (p : ℕ) [NeZero p]
    {S R : Type u} [CommRing S] [CommRing R] (r : R →+* S ⧸ factorialDvdPowIdeal S)
    [HasExt.{t} (CompleteTorsionFreeAlg p S ⥤ AddCommGrpCat.{max u w})]
    (V : CommAlgCat.{u} R ⥤ Type (max u w))
    (hV : ∀ (Q : ObjectProperty (CommAlgCat.{u} R ⥤ AddCommGrpCat.{max u w})) [Q.IsClosedClass],
      (∀ B : CommAlgCat.{u} R,
        Q (uliftCoyoneda.{w}.obj (Opposite.op B) ⋙ AddCommGrpCat.free)) →
      Q (V ⋙ AddCommGrpCat.free)) :
    HasFlatBaseChange.{t}
      ((factorialDvdPowReduction p r ⋙ V) ⋙ AddCommGrpCat.free) := by
  let : Algebra R (S ⧸ factorialDvdPowIdeal S) := r.toAlgebra
  let P : ObjectProperty (CompleteTorsionFreeAlg p S ⥤ AddCommGrpCat.{max u w}) :=
    fun N ↦ HasFlatBaseChange.{t} N
  have : P.IsClosedClass := isClosedClass_hasFlatBaseChange.{t}
  let W := (Functor.whiskeringLeft (CompleteTorsionFreeAlg p S) (CommAlgCat.{u} R)
    AddCommGrpCat.{max u w}).obj (factorialDvdPowReduction p r)
  have hQ (B : CommAlgCat.{u} R) :
      (P.inverseImage W) (uliftCoyoneda.{w}.obj (Opposite.op B) ⋙ AddCommGrpCat.free) := by
    have eAdj : uliftCoyoneda.{w}.obj
          (Opposite.op (CommAlgCat.of (S ⧸ factorialDvdPowIdeal S)
            ((S ⧸ factorialDvdPowIdeal S) ⊗[R] B))) ≅
        CommAlgCat.restrictScalars.{u} (algebraMap R (S ⧸ factorialDvdPowIdeal S)) ⋙
          uliftCoyoneda.{w}.obj (Opposite.op B) :=
      Functor.isoWhiskerRight
        ((CommAlgCat.extendRestrictScalarsAdj.{u, u, u} R
            (S ⧸ factorialDvdPowIdeal S)).compCoyonedaIso.app (Opposite.op B))
        uliftFunctor.{w}
    have e := Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (factorialDvdPowQuotient p S) eAdj) AddCommGrpCat.free
    exact HasFlatBaseChange.of_iso.{t} e
      (hasFlatBaseChange_free_factorialDvdPowQuotient_coyoneda.{t, w} p _)
  exact hV (P.inverseImage W) hQ

end DividedPowerReduction

end CategoryTheory.Functor
