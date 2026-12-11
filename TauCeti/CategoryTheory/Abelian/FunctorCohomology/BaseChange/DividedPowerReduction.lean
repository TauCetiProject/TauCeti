/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.CechDescent
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

import Mathlib.Algebra.MvPolynomial.CommRing
-- Needed for `ObjectProperty.IsClosedClass (P.inverseImage W)` in the final theorem.
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope

/-!
# Flat base change for functors of points modulo divided powers

For a natural number `p` and a commutative ring `S`, let `TauCeti.CompleteTorsionFreeAlg p S` be
the full subcategory of `CommAlgCat S` consisting of `p`-adically complete, `p`-torsion-free
`S`-algebras (those `B` satisfying `IsAdicComplete (Ideal.span {(p : B)}) B` and
`IsSMulRegular B (p : B)`). Sending `B` to the quotient `B ⧸ factorialDvdPowIdeal B` modulo the
ideal `𝔡(B)` of elements with divided powers (`TauCeti.factorialDvdPowIdeal`) defines a functor
`TauCeti.factorialDvdPowQuotient p S : CompleteTorsionFreeAlg p S ⥤ CommAlgCat (S ⧸ 𝔡(S))`, and
composing with restriction of scalars along a ring map `r : R →+* S ⧸ 𝔡(S)` gives
`TauCeti.factorialDvdPowReductionFunctor p r : CompleteTorsionFreeAlg p S ⥤ CommAlgCat R`.

## Main definitions

* `TauCeti.CompleteTorsionFreeAlg p S`: the full subcategory of `p`-complete, `p`-torsion-free
  `S`-algebras.
* `TauCeti.factorialDvdPowQuotientAlgebra`: the canonical `S ⧸ 𝔡(S)`-algebra structure on
  `B ⧸ 𝔡(B)` via `Ideal.Quotient.algebraQuotientOfLEComap`.
* `TauCeti.factorialDvdPowQuotient p S`: the functor `B ↦ B ⧸ 𝔡(B)` into `CommAlgCat (S ⧸ 𝔡(S))`.
* `TauCeti.factorialDvdPowReductionFunctor p r`: the composite with `CommAlgCat.restrictScalars r`.

## Main results

* `TauCeti.isSMulRegular_completeTorsionFreeAlg`: objects of `CompleteTorsionFreeAlg p S` are
  `p`-torsion-free.
* `TauCeti.factorialDvdPowQuotientAlgebra_algebraMap_mk`,
  `TauCeti.factorialDvdPowQuotient_map_mk`, `TauCeti.factorialDvdPowReductionFunctor_eq`:
  characterising equations for the quotient algebra and reduction functors.
* `CategoryTheory.Functor.hasFlatBaseChange_free_factorialDvdPowQuotient_coyoneda`: for
  `[NeZero p]` and any `G : CommAlgCat (S ⧸ 𝔡(S))`, the free abelian functor on
  `B ↦ Hom_{S/𝔡(S)}(G, B ⧸ 𝔡(B))` has flat base change. The proof applies Čech descent
  (`CategoryTheory.Functor.hasFlatBaseChange_free_of_witnessed`) to elementwise lifts `G → B`,
  corepresenting the `(m + 1)`-witness functor by `TauCeti.completedPDEnvelope p`.
* `CategoryTheory.Functor.hasFlatBaseChange_free_factorialDvdPowReduction`: for any functor
  `V : CommAlgCat R ⥤ Type (max u w)` whose free abelian functor belongs to every closed class
  containing the free abelian functors of all corepresentables (in particular, any charting
  subfunctor built from affine charts), the free abelian functor on `B ↦ V(B ⧸ 𝔡(B))` on
  `CompleteTorsionFreeAlg p S` has flat base change.

## Provenance

Adapted and generalized from `New.Variety.HasFlatBaseChange.pdReduction_reprBy` and
`New.Variety.hasFlatBaseChange_freeAb_pdReduction_of_isCharting` in
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory TensorProduct

universe t w v u

namespace TauCeti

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

/-- The canonical `S ⧸ factorialDvdPowIdeal S`-algebra structure on `B ⧸ factorialDvdPowIdeal B`
for any `S`-algebra `B`, built via `Ideal.Quotient.algebraQuotientOfLEComap`. -/
@[instance_reducible]
noncomputable def factorialDvdPowQuotientAlgebra (S B : Type u) [CommRing S] [CommRing B]
    [Algebra S B] :
    Algebra (S ⧸ factorialDvdPowIdeal S) (B ⧸ factorialDvdPowIdeal B) :=
  Ideal.Quotient.algebraQuotientOfLEComap (factorialDvdPowIdeal_le_comap (algebraMap S B))

/-- On cosets, the structure map of `factorialDvdPowQuotientAlgebra` applies `algebraMap S B`. -/
@[simp]
theorem factorialDvdPowQuotientAlgebra_algebraMap_mk {S B : Type u} [CommRing S] [CommRing B]
    [Algebra S B] (s : S) :
    @algebraMap (S ⧸ factorialDvdPowIdeal S) (B ⧸ factorialDvdPowIdeal B) _ _
        (factorialDvdPowQuotientAlgebra S B) (Ideal.Quotient.mk (factorialDvdPowIdeal S) s) =
      Ideal.Quotient.mk (factorialDvdPowIdeal B) (algebraMap S B s) := by
  rfl

/-- The quotient `B ⧸ factorialDvdPowIdeal B` as an `S ⧸ factorialDvdPowIdeal S`-algebra,
functorial on `CompleteTorsionFreeAlg p S`. -/
@[expose] noncomputable def factorialDvdPowQuotient (p : ℕ) (S : Type u) [CommRing S] :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S) where
  obj B :=
    @CommAlgCat.of (S ⧸ factorialDvdPowIdeal S) _ (B.obj ⧸ factorialDvdPowIdeal B.obj) _
      (factorialDvdPowQuotientAlgebra S B.obj)
  map {B B'} f :=
    letI := factorialDvdPowQuotientAlgebra S B.obj
    letI := factorialDvdPowQuotientAlgebra S B'.obj
    CommAlgCat.ofHom
      { toRingHom := Ideal.quotientMap (factorialDvdPowIdeal B'.obj) f.hom.hom.toRingHom
          (factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom)
        commutes' := fun c ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact congrArg (Ideal.Quotient.mk _) (f.hom.hom.commutes s) }
  map_id B := by
    let := factorialDvdPowQuotientAlgebra S B.obj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp {X Y Z} f g := by
    let := factorialDvdPowQuotientAlgebra S X.obj
    let := factorialDvdPowQuotientAlgebra S Z.obj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- On cosets, `(factorialDvdPowQuotient p S).map f` applies `f.hom.hom` and reduces modulo
`factorialDvdPowIdeal`. -/
@[simp]
theorem factorialDvdPowQuotient_map_mk {p : ℕ} {S : Type u} [CommRing S]
    {B B' : CompleteTorsionFreeAlg p S} (f : B ⟶ B') (b : B.obj) :
    ((factorialDvdPowQuotient p S).map f).hom
        (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) b) =
      Ideal.Quotient.mk (factorialDvdPowIdeal B'.obj) (f.hom.hom b) :=
  Ideal.quotientMap_mk (H := factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom) (x := b)

/-- Reduction modulo `factorialDvdPowIdeal`, viewed as a functor into `CommAlgCat R` via a ring
homomorphism `r : R →+* S ⧸ factorialDvdPowIdeal S`. -/
noncomputable def factorialDvdPowReductionFunctor (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} R :=
  factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r

/-- `factorialDvdPowReductionFunctor p r` is the composite of `factorialDvdPowQuotient p S` with
`CommAlgCat.restrictScalars r`. -/
theorem factorialDvdPowReductionFunctor_eq (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    factorialDvdPowReductionFunctor p r =
      factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r := by
  rfl

private def factorialDvdPowLiftRel (p : ℕ) {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) :
    Subfunctor
      ((factorialDvdPowQuotient p S ⋙ uliftCoyoneda.{w}.obj (Opposite.op G)) ⊗
        { obj := fun B ↦ ULift.{w} (G → B.obj)
          map := fun f ↦ TypeCat.ofHom fun l ↦ ⟨fun g ↦ f.hom.hom (l.down g)⟩ }) where
  obj B := { pair | ∀ g : G,
    Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) (pair.snd.down g) = pair.fst.down.hom g }
  map f pair hpair g :=
    (factorialDvdPowQuotient_map_mk f (pair.snd.down g)).symm.trans (congrArg _ (hpair g))

private noncomputable def factorialDvdPowLiftEval {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    MvPolynomial (Fin (m + 1) × G) S →+* G :=
  MvPolynomial.eval₂Hom
    ((algebraMap (S ⧸ factorialDvdPowIdeal S) G).comp
      (Ideal.Quotient.mk (factorialDvdPowIdeal S)))
    _root_.Prod.snd

private theorem factorialDvdPowLiftEval_surjective {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    Function.Surjective (factorialDvdPowLiftEval G m) :=
  fun g ↦ ⟨MvPolynomial.X (0, g), by simp [factorialDvdPowLiftEval]⟩

private noncomputable def factorialDvdPowLiftEnvelope (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    CompleteTorsionFreeAlg p S :=
  ⟨CommAlgCat.of S (completedPDEnvelope p {f | factorialDvdPowLiftEval G m f = 0}),
    inferInstance, completedPDEnvelope.isSMulRegular_natCast⟩

private lemma factorialDvdPowLiftEval_ker_le (p : ℕ) [NeZero p] {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    RingHom.ker (factorialDvdPowLiftEval G m) ≤
      RingHom.ker ((Ideal.Quotient.mk
        (factorialDvdPowIdeal (factorialDvdPowLiftEnvelope p G m).obj)).comp
          (completedPDEnvelope.of (p := p) (S := S)
            (J := {f | factorialDvdPowLiftEval G m f = 0})).toRingHom) := fun x hf ↦ by
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  have hmem : completedPDEnvelope.of (p := p) (S := S)
      (J := {f | factorialDvdPowLiftEval G m f = 0}) x ∈
      factorialDvdPowIdeal (completedPDEnvelope p {f | factorialDvdPowLiftEval G m f = 0}) := by
    rw [completedPDEnvelope.of_apply]
    exact completedPDEnvelope.algebraMap_mem_factorialDvdPowIdeal hf
  exact hmem

private noncomputable def factorialDvdPowLiftUniversalRingHom (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    G →+* (factorialDvdPowLiftEnvelope p G m).obj ⧸
      factorialDvdPowIdeal (factorialDvdPowLiftEnvelope p G m).obj :=
  (factorialDvdPowLiftEval G m).liftOfSurjective (factorialDvdPowLiftEval_surjective G m)
    ⟨_, factorialDvdPowLiftEval_ker_le p G m⟩

private lemma factorialDvdPowLiftUniversalRingHom_eval (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ)
    (x : MvPolynomial (Fin (m + 1) × G) S) :
    factorialDvdPowLiftUniversalRingHom p G m (factorialDvdPowLiftEval G m x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal (factorialDvdPowLiftEnvelope p G m).obj)
        (completedPDEnvelope.of (p := p) (S := S)
          (J := {f | factorialDvdPowLiftEval G m f = 0}) x) :=
  (factorialDvdPowLiftEval G m).liftOfSurjective_comp_apply
    (factorialDvdPowLiftEval_surjective G m) ⟨_, factorialDvdPowLiftEval_ker_le p G m⟩ x

private noncomputable def factorialDvdPowLiftUniversalHom (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    G ⟶ (factorialDvdPowQuotient p S).obj (factorialDvdPowLiftEnvelope p G m) :=
  letI := factorialDvdPowQuotientAlgebra S (factorialDvdPowLiftEnvelope p G m).obj
  CommAlgCat.ofHom
    { toRingHom := factorialDvdPowLiftUniversalRingHom p G m
      commutes' := fun c ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hC : factorialDvdPowLiftEval G m (MvPolynomial.C s) =
            algebraMap (S ⧸ factorialDvdPowIdeal S) G (Ideal.Quotient.mk _ s) := by
          simp [factorialDvdPowLiftEval]
        simp only [RingHom.toFun_eq_coe]
        rw [← hC, factorialDvdPowLiftUniversalRingHom_eval, ← MvPolynomial.algebraMap_eq,
          AlgHom.commutes, factorialDvdPowQuotientAlgebra_algebraMap_mk]
        rfl }

private noncomputable def factorialDvdPowLiftUniversal (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).obj
      (factorialDvdPowLiftEnvelope p G m) :=
  ⟨(⟨factorialDvdPowLiftUniversalHom p G m⟩,
    fun i ↦ ⟨fun g ↦ completedPDEnvelope.of (p := p) (S := S)
      (J := {f | factorialDvdPowLiftEval G m f = 0}) (MvPolynomial.X (i, g))⟩),
   fun i g ↦ by
     have hX : factorialDvdPowLiftEval G m (MvPolynomial.X (i, g)) = g := by
       simp [factorialDvdPowLiftEval]
     exact (factorialDvdPowLiftUniversalRingHom_eval p G m (MvPolynomial.X (i, g))).symm.trans
       (congrArg (factorialDvdPowLiftUniversalRingHom p G m) hX)⟩

private theorem factorialDvdPowLiftUniversal_fst_eval (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ)
    (x : MvPolynomial (Fin (m + 1) × G) S) :
    (factorialDvdPowLiftUniversal.{w} p G m).val.fst.down.hom (factorialDvdPowLiftEval G m x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal (factorialDvdPowLiftEnvelope p G m).obj)
        (completedPDEnvelope.of (p := p) (S := S) x) :=
  factorialDvdPowLiftUniversalRingHom_eval p G m x

private theorem factorialDvdPowLift_aeval_comp {p : ℕ} {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) {B : CompleteTorsionFreeAlg p S}
    (e : (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).obj B) :
    (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)).comp
        (MvPolynomial.aeval (R := S) fun q : Fin (m + 1) × G ↦
          (e.val.snd q.fst).down q.snd).toRingHom =
      e.val.fst.down.hom.toRingHom.comp (factorialDvdPowLiftEval G m) := by
  apply MvPolynomial.ringHom_ext
  · intro s
    have h1 : (MvPolynomial.aeval (R := S) fun q : Fin (m + 1) × G ↦
        (e.val.snd q.fst).down q.snd) (MvPolynomial.C s) = algebraMap S B.obj s :=
      MvPolynomial.aeval_C _ s
    have h2 : factorialDvdPowLiftEval G m (MvPolynomial.C s) =
        algebraMap (S ⧸ factorialDvdPowIdeal S) G (Ideal.Quotient.mk _ s) := by
      simp [factorialDvdPowLiftEval]
    exact (congrArg (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)) h1).trans <|
      (factorialDvdPowQuotientAlgebra_algebraMap_mk (S := S) (B := B.obj) s).symm.trans <|
        (e.val.fst.down.hom.commutes (Ideal.Quotient.mk _ s)).symm.trans
          (congrArg e.val.fst.down.hom h2.symm)
  · rintro ⟨i, g⟩
    have h1 : (MvPolynomial.aeval (R := S) fun q : Fin (m + 1) × G ↦
        (e.val.snd q.fst).down q.snd) (MvPolynomial.X (i, g)) = (e.val.snd i).down g :=
      MvPolynomial.aeval_X _ (i, g)
    have h2 : factorialDvdPowLiftEval G m (MvPolynomial.X (i, g)) = g := by
      simp [factorialDvdPowLiftEval]
    exact (congrArg (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)) h1).trans <|
      (e.property i g).trans (congrArg e.val.fst.down.hom h2.symm)

private theorem isCorepresentable_witnessed_factorialDvdPowLiftRel (p : ℕ) [NeZero p] {S : Type u}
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
    let φ : E ⟶ B := ObjectProperty.homMk (CommAlgCat.ofHom g)
    refine ⟨φ, Subtype.ext (Prod.ext ?_ ?_), fun f hf ↦ ?_⟩
    · apply ULift.ext; apply CommAlgCat.hom_ext; apply AlgHom.ext; intro a
      obtain ⟨x, rfl⟩ := factorialDvdPowLiftEval_surjective G m a
      rw [Witnessed.functor_map_apply_fst]
      exact ((congrArg ((factorialDvdPowQuotient p S).map φ).hom
          (factorialDvdPowLiftUniversal_fst_eval.{w} p G m x)).trans
        (factorialDvdPowQuotient_map_mk φ (completedPDEnvelope.of (p := p) (S := S) x))).trans <|
        (congrArg (Ideal.Quotient.mk _) (AlgHom.congr_fun hg x)).trans
          (congrArg (fun ψ : MvPolynomial (Fin (m + 1) × G) S →+* _ ↦ ψ x) hcomp)
    · funext i; apply ULift.ext; funext b
      rw [Witnessed.functor_map_apply_snd]
      exact (AlgHom.congr_fun hg (MvPolynomial.X (i, b))).trans
        (MvPolynomial.aeval_X (R := S) _ (i, b))
    · apply ObjectProperty.hom_ext; apply CommAlgCat.hom_ext
      refine hguniq f.hom.hom (MvPolynomial.algHom_ext fun ⟨i, b⟩ ↦ ?_)
      have hi : f.hom.hom ((z.val.snd i).down b) = (e.val.snd i).down b :=
        congrArg (fun t : F.obj B ↦ (t.val.snd i).down b) hf
      exact hi.trans (MvPolynomial.aeval_X (R := S)
        (fun q : Fin (m + 1) × G ↦ (e.val.snd q.fst).down q.snd) (i, b)).symm
  exact ⟨E, ⟨{ homEquiv := fun {B} ↦ Equiv.ofBijective _ (hbij B)
               homEquiv_comp := fun f g ↦ by simp [F] }⟩⟩

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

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
      ((factorialDvdPowReductionFunctor p r ⋙ V) ⋙ AddCommGrpCat.free) := by
  let : Algebra R (S ⧸ factorialDvdPowIdeal S) := r.toAlgebra
  let P : ObjectProperty (CompleteTorsionFreeAlg p S ⥤ AddCommGrpCat.{max u w}) :=
    fun N ↦ HasFlatBaseChange.{t} N
  have : P.IsClosedClass := isClosedClass_hasFlatBaseChange.{t}
  let W := (Functor.whiskeringLeft (CompleteTorsionFreeAlg p S) (CommAlgCat.{u} R)
    AddCommGrpCat.{max u w}).obj (factorialDvdPowReductionFunctor p r)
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

end CategoryTheory.Functor
