/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.CompleteTorsionFree
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.CechDescent

import Mathlib.Algebra.MvPolynomial.CommRing
-- Needed for `ObjectProperty.IsClosedClass (P.inverseImage W)` in the final theorem.
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope

/-!
# Flat base change for functors of points modulo divided powers

For a nonzero natural number `p`, a commutative ring `S`, and a ring homomorphism
`r : R →+* S ⧸ factorialDvdPowIdeal S`, we prove flat base change for the free abelian functor on
`B ↦ V(B ⧸ 𝔡(B))` on `TauCeti.CompleteTorsionFreeAlg p S`.

## Main results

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

@[simp]
private lemma factorialDvdPowLiftEval_C {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) (s : S) :
    factorialDvdPowLiftEval G m (MvPolynomial.C s) =
      algebraMap (S ⧸ factorialDvdPowIdeal S) G (Ideal.Quotient.mk (factorialDvdPowIdeal S) s) := by
  simp [factorialDvdPowLiftEval]

@[simp]
private lemma factorialDvdPowLiftEval_X {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) (i : Fin (m + 1)) (g : G) :
    factorialDvdPowLiftEval G m (MvPolynomial.X (i, g)) = g := by
  simp [factorialDvdPowLiftEval]

private theorem factorialDvdPowLiftEval_surjective {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    Function.Surjective (factorialDvdPowLiftEval G m) :=
  fun g ↦ ⟨MvPolynomial.X (0, g), factorialDvdPowLiftEval_X G m 0 g⟩

private noncomputable abbrev factorialDvdPowLiftEnvelopeRing (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) : Type u :=
  completedPDEnvelope p {f | factorialDvdPowLiftEval G m f = 0}

private noncomputable abbrev factorialDvdPowLiftEnvelope (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    CompleteTorsionFreeAlg p S :=
  ⟨CommAlgCat.of S (factorialDvdPowLiftEnvelopeRing p G m),
    inferInstance, completedPDEnvelope.isSMulRegular_natCast⟩

private lemma factorialDvdPowLiftEval_ker_le (p : ℕ) [NeZero p] {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    RingHom.ker (factorialDvdPowLiftEval G m) ≤
      RingHom.ker ((Ideal.Quotient.mk
        (factorialDvdPowIdeal (factorialDvdPowLiftEnvelopeRing p G m))).comp
          (completedPDEnvelope.of (p := p) (S := S)
            (J := {f | factorialDvdPowLiftEval G m f = 0})).toRingHom) := fun x hf ↦ by
  rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.Quotient.eq_zero_iff_mem, completedPDEnvelope.of_apply]
  exact completedPDEnvelope.algebraMap_mem_factorialDvdPowIdeal hf

private noncomputable def factorialDvdPowLiftUniversalRingHom (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    G →+* factorialDvdPowLiftEnvelopeRing p G m ⧸
      factorialDvdPowIdeal (factorialDvdPowLiftEnvelopeRing p G m) :=
  (factorialDvdPowLiftEval G m).liftOfSurjective (factorialDvdPowLiftEval_surjective G m)
    ⟨_, factorialDvdPowLiftEval_ker_le p G m⟩

private lemma factorialDvdPowLiftUniversalRingHom_eval (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ)
    (x : MvPolynomial (Fin (m + 1) × G) S) :
    factorialDvdPowLiftUniversalRingHom p G m (factorialDvdPowLiftEval G m x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal (factorialDvdPowLiftEnvelopeRing p G m))
        (completedPDEnvelope.of (p := p) (S := S)
          (J := {f | factorialDvdPowLiftEval G m f = 0}) x) :=
  (factorialDvdPowLiftEval G m).liftOfSurjective_comp_apply
    (factorialDvdPowLiftEval_surjective G m) ⟨_, factorialDvdPowLiftEval_ker_le p G m⟩ x

private noncomputable def factorialDvdPowLiftUniversalHom (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    G ⟶ (factorialDvdPowQuotient p S).obj (factorialDvdPowLiftEnvelope p G m) :=
  letI := factorialDvdPowQuotientAlgebra S (factorialDvdPowLiftEnvelopeRing p G m)
  CommAlgCat.ofHom
    { toRingHom := factorialDvdPowLiftUniversalRingHom p G m
      commutes' := fun c ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
        simp only [RingHom.toFun_eq_coe, ← factorialDvdPowLiftEval_C G m s,
          factorialDvdPowLiftUniversalRingHom_eval, ← MvPolynomial.algebraMap_eq,
          AlgHom.commutes, factorialDvdPowQuotientAlgebra_algebraMap_mk] }

@[simp]
private lemma factorialDvdPowLiftUniversalHom_hom_apply (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) (g : G) :
    (factorialDvdPowLiftUniversalHom p G m).hom g =
      factorialDvdPowLiftUniversalRingHom p G m g :=
  rfl

private noncomputable def factorialDvdPowLiftUniversal (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).obj
      (factorialDvdPowLiftEnvelope p G m) :=
  ⟨(⟨factorialDvdPowLiftUniversalHom p G m⟩,
    fun i ↦ ⟨fun g ↦ completedPDEnvelope.of (p := p) (S := S)
      (J := {f | factorialDvdPowLiftEval G m f = 0}) (MvPolynomial.X (i, g))⟩),
   fun i g ↦ by
     dsimp only
     rw [factorialDvdPowLiftUniversalHom_hom_apply, ← factorialDvdPowLiftUniversalRingHom_eval,
       factorialDvdPowLiftEval_X]⟩

@[simp]
private lemma factorialDvdPowLiftUniversal_fst_down (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) :
    (factorialDvdPowLiftUniversal.{w} p G m).val.fst.down =
      factorialDvdPowLiftUniversalHom p G m :=
  rfl

private theorem factorialDvdPowLiftUniversal_fst_eval (p : ℕ) [NeZero p] {S : Type u}
    [CommRing S] (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ)
    (x : MvPolynomial (Fin (m + 1) × G) S) :
    (factorialDvdPowLiftUniversal.{w} p G m).val.fst.down.hom (factorialDvdPowLiftEval G m x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal (factorialDvdPowLiftEnvelope p G m).obj)
        (completedPDEnvelope.of (p := p) (S := S) x) := by
  rw [factorialDvdPowLiftUniversal_fst_down, factorialDvdPowLiftUniversalHom_hom_apply,
    factorialDvdPowLiftUniversalRingHom_eval]

private theorem factorialDvdPowLift_aeval_comp {p : ℕ} {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S)) (m : ℕ) {B : CompleteTorsionFreeAlg p S}
    (e : (Witnessed.functor (factorialDvdPowLiftRel.{w} p G) (m + 1)).obj B)
    (x : MvPolynomial (Fin (m + 1) × G) S) :
    Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)
        (MvPolynomial.aeval (R := S)
          (fun q : Fin (m + 1) × G ↦ (e.val.snd q.fst).down q.snd) x) =
      e.val.fst.down.hom (factorialDvdPowLiftEval G m x) := by
  -- (factorialDvdPowQuotient p S).obj B has carrier B.obj ⧸ factorialDvdPowIdeal B.obj with
  -- the same CommRing instance and actorialDvdPowQuotientAlgebra S B.obj as its algebra
  -- structure, so Ideal.Quotient.mk targets (factorialDvdPowQuotient p S).obj B as a RingHom.
  let q : B.obj →+* (factorialDvdPowQuotient p S).obj B :=
    Ideal.Quotient.mk (factorialDvdPowIdeal B.obj)
  have hhom :
      q.comp (MvPolynomial.aeval (R := S)
          (fun t : Fin (m + 1) × G ↦ (e.val.snd t.fst).down t.snd)).toRingHom =
        e.val.fst.down.hom.toRingHom.comp (factorialDvdPowLiftEval G m) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, factorialDvdPowLiftEval_C, e.val.fst.down.hom.commutes]
      exact (factorialDvdPowQuotientAlgebra_algebraMap_mk (S := S) (B := B.obj) s).symm
    · rintro ⟨i, g⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, factorialDvdPowLiftEval_X]
      exact e.property i g
  exact RingHom.congr_fun hhom x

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
    have hk_mem : ∀ f ∈ ({f | factorialDvdPowLiftEval G m f = 0} :
        Set (MvPolynomial (Fin (m + 1) × G) S)), k f ∈ factorialDvdPowIdeal B.obj := fun f hf ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      -- (factorialDvdPowQuotient p S).obj B has carrier B.obj ⧸ factorialDvdPowIdeal B.obj
      -- with the same CommRing (hence Zero) instance.
      exact (factorialDvdPowLift_aeval_comp.{w} G m e f).trans
        (by rw [hf]; exact map_zero e.val.fst.down.hom)
    obtain ⟨g, hg, hguniq⟩ := AlgHom.existsUnique_lift_completedPDEnvelope
      (isSMulRegular_completeTorsionFreeAlg p B) k hk_mem
    let φ : E ⟶ B := ObjectProperty.homMk (CommAlgCat.ofHom g)
    refine ⟨φ, Subtype.ext (Prod.ext ?_ ?_), fun f hf ↦ ?_⟩
    · apply ULift.ext; apply CommAlgCat.hom_ext; apply AlgHom.ext; intro a
      obtain ⟨x, rfl⟩ := factorialDvdPowLiftEval_surjective G m a
      rw [Witnessed.functor_map_apply_fst, ← factorialDvdPowLift_aeval_comp.{w} G m e x,
        ← AlgHom.congr_fun hg x]
      exact (congrArg ((factorialDvdPowQuotient p S).map φ).hom
          (factorialDvdPowLiftUniversal_fst_eval.{w} p G m x)).trans
        (factorialDvdPowQuotient_map_mk φ (completedPDEnvelope.of (p := p) (S := S) x))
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
    (fun B y ↦ ⟨⟨fun g ↦ Quotient.out (y.down.hom g)⟩,
      fun g ↦ Ideal.Quotient.mk_out (y.down.hom g)⟩)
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
    have hr : algebraMap R (S ⧸ factorialDvdPowIdeal S) = r := RingHom.algebraMap_toAlgebra r
    rw [hr] at eAdj
    have e :
        (factorialDvdPowQuotient p S ⋙
          uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of (S ⧸ factorialDvdPowIdeal S)
            ((S ⧸ factorialDvdPowIdeal S) ⊗[R] B)))) ⋙ AddCommGrpCat.free ≅
          (factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars.{u} r) ⋙
            (uliftCoyoneda.{w}.obj (Opposite.op B) ⋙ AddCommGrpCat.free) :=
      Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft (factorialDvdPowQuotient p S) eAdj) AddCommGrpCat.free ≪≫
        Functor.isoWhiskerRight
          (Functor.associator (factorialDvdPowQuotient p S) (CommAlgCat.restrictScalars.{u} r)
            (uliftCoyoneda.{w}.obj (Opposite.op B))).symm AddCommGrpCat.free ≪≫
        Functor.associator (factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars.{u} r)
          (uliftCoyoneda.{w}.obj (Opposite.op B)) AddCommGrpCat.free
    dsimp only [ObjectProperty.inverseImage, W, P, Functor.whiskeringLeft]
    rw [factorialDvdPowReduction_def]
    exact HasFlatBaseChange.of_iso.{t} e
      (hasFlatBaseChange_free_factorialDvdPowQuotient_coyoneda.{t, w} p _)
  exact hV (P.inverseImage W) hQ

end CategoryTheory.Functor
