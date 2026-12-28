/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Negligible
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Ideal
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
public import TauCeti.QuantumGroups.QuantumInteger.QuantumOrder
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClebschGordan
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Semisimple
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Generation

/-!
# The semisimple quotient of the Temperley–Lieb category at a root of unity

The negligible morphisms of the Temperley–Lieb category `TLCat R δ` form a tensor ideal, which
extends to the additive and idempotent envelope `Karoubi (Mat_ (TLCat R δ))`. This file describes
the quotient of the envelope by this ideal when `[1], …, [n]` are units and `[n + 1] = 0`, in terms
of the images of the objects `X_0, …, X_(n - 1)` cut out by the Jones–Wenzl projections
`f_0, …, f_(n - 1)`.

Over a local ring these images form a split simple family: they have only scalar endomorphisms,
there are no nonzero morphisms between distinct ones, and every object is a finite biproduct of
them. Over a field, of any characteristic, the condition says that `[n + 1]` is the first quantum
integer that vanishes. The quotient is then semisimple, with exactly these `n` simple objects.

The proof has two steps, which work over every commutative ring.

* In the quotient, every object is a direct summand of a finite biproduct of `X_0, …, X_(n - 1)`. It
  is enough to show this for the objects `of m`, by induction on `m`. For `m < n` it holds before
  the quotient is taken. For `m = n + k` the morphism `f_n ▷ of k` is negligible, and it is the
  identity of `of m` up to morphisms through fewer than `m` points.
* The endomorphisms of `X_a` and the morphisms between distinct ones are known in the envelope, and
  the functor to the quotient is full. A multiple `r • f_a` with `a < n` is negligible only for
  `r = 0`, because its trace is `r * [a + 1]`.

The ideal in the envelope is the extension of the negligible ideal of `TLCat R δ`: the morphisms
whose matrix entries are negligible. This file does not compare it with the negligible morphisms of
a pivotal structure on the envelope.

## Main definitions

* `TauCeti.TLCat.NegligibleQuotient R δ`: the quotient category.
* `TauCeti.TLCat.quotientJonesWenzl`: the images of `X_0, …, X_(n - 1)` in it.

## Main results

* `TauCeti.TLCat.isZero_toMonoidalQuotient_toEnvelope_jonesWenzlObj_iff`: if `[1], …, [m]` are
  units, then `X_m` is zero in the quotient exactly when `[m + 1] = 0`.
* `TauCeti.TLCat.bijective_algebraMap_end_quotientJonesWenzl`: the endomorphisms of these objects
  are the scalars, over every commutative ring.
* `TauCeti.TLCat.isSplitSimpleFamily_quotientJonesWenzl`: over a local ring, the images of
  `X_0, …, X_(n - 1)` form a split simple family of the quotient. So over a field the quotient is an
  abelian category, by `TauCeti.IsSplitSimpleFamily.abelian`.
* `TauCeti.TLCat.isFiniteSemisimpleCategory_negligibleQuotient`: over a field the quotient is finite
  semisimple.
* `TauCeti.TLCat.simple_iff_existsUnique_iso_quotientJonesWenzl` and
  `TauCeti.TLCat.card_simpleClasses_negligibleQuotient`: over a field, the classification of the
  simple objects, and their number `n`.
* `TauCeti.TLCat.nonempty_quotientJonesWenzl_last_tensor_one_iso`: the truncated fusion rule
  `X_(n - 1) ⊗ X_1 ≅ X_(n - 2)` for `n ≥ 2`, over every commutative ring.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §5.4, over the
  complex numbers.
* F. M. Goodman, H. Wenzl, *Ideals in the Temperley Lieb category*, arXiv:math/0206301.
-/

public section

open CategoryTheory MonoidalCategory Idempotents Limits

namespace TauCeti.TLCat

universe u

section CommRing

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

variable (R δ) in
/-- The negligible ideal of the Temperley–Lieb category, extended to its additive and idempotent
envelope: the morphisms whose matrix entries are negligible. -/
noncomputable abbrev envelopeNegligibleIdeal : MonoidalIdeal (Karoubi (Mat_ (TLCat R δ))) :=
  (negligibleIdeal (leftNegligibleIdeal_eq_rightNegligibleIdeal (TLCat R δ))).mat.karoubi

variable (R δ) in
/-- **The quotient of the Temperley–Lieb category by its negligible morphisms**, taken in the
additive and idempotent envelope. Over a field in which some quantum integer `[k]` with `k ≥ 1`
vanishes, this is the root-of-unity quotient. -/
abbrev NegligibleQuotient : Type (max 1 u) :=
  MonoidalQuotient (envelopeNegligibleIdeal R δ)

/-- The images of the objects `X_0, …, X_(n - 1)` in the quotient by the negligible morphisms, when
`[1], …, [n]` are units. -/
noncomputable abbrev quotientJonesWenzl (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (a : Fin n) : NegligibleQuotient R δ :=
  (toMonoidalQuotient (envelopeNegligibleIdeal R δ)).obj ((Karoubi.toEnvelope (TLCat R δ)).obj
    (jonesWenzlObj a (isUnit_qInt_of_le a.isLt.le h)))

/-- The image of a morphism between formal summands of objects of `TLCat R δ` is zero in the
quotient exactly when its underlying morphism is negligible. -/
theorem toMonoidalQuotient_map_toEnvelope_map_eq_zero_iff {P Q : Karoubi (TLCat R δ)}
    {f : P ⟶ Q} :
    (toMonoidalQuotient (envelopeNegligibleIdeal R δ)).map
      ((Karoubi.toEnvelope (TLCat R δ)).map f) = 0 ↔ IsLeftNegligible f.f := by
  rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff, MonoidalIdeal.toEnvelope_map_mem_iff,
    mem_negligibleIdeal_hom]

/-- When `[1], …, [n]` are units, the image of `X_n` in the quotient is zero exactly when
`[n + 1] = 0`. -/
theorem isZero_toMonoidalQuotient_toEnvelope_jonesWenzlObj_iff
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    IsZero ((toMonoidalQuotient (envelopeNegligibleIdeal R δ)).obj
      ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj n h))) ↔ qInt R δ (n + 1) = 0 := by
  rw [MorphismIdeal.isZero_quotientFunctor_obj_iff, ← CategoryTheory.Functor.map_id,
    MonoidalIdeal.toEnvelope_map_mem_iff, mem_negligibleIdeal_hom, Karoubi.id_f]
  -- The idempotent of the formal summand `X_n` is `f_n` by definition (`jonesWenzlObj_p`).
  exact isLeftNegligible_jonesWenzlHom_iff h

/-- **The endomorphisms of `X_a` in the quotient are the scalars**, for `a < n`, when `[1], …, [n]`
are units. -/
theorem bijective_algebraMap_end_quotientJonesWenzl
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (a : Fin n) :
    Function.Bijective (algebraMap R (End (quotientJonesWenzl h a))) := by
  let F := Karoubi.toEnvelope (TLCat R δ) ⋙ toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  have ha := isUnit_qInt_of_le a.isLt.le h
  -- The structure map is `R ≃ End X_a` before the quotient is taken, followed by the functor.
  let φ : R →ₐ[R] End (quotientJonesWenzl h a) :=
    (F.mapEndAlgHom R (jonesWenzlObj a ha)).comp (endJonesWenzlObjEquiv (a : ℕ) ha : R →ₐ[R] _)
  have hφ : ⇑(algebraMap R (End (quotientJonesWenzl h a))) = φ :=
    funext fun r ↦ (φ.commutes r).symm
  rw [hφ]
  refine ⟨(injective_iff_map_eq_zero φ).2 fun r hr ↦ ?_,
    ((F.mapEndAlgHom_surjective_iff R _).2 F.map_surjective).comp
      (endJonesWenzlObjEquiv (a : ℕ) ha).surjective⟩
  have h0 := toMonoidalQuotient_map_toEnvelope_map_eq_zero_iff.1 <|
    (F.mapEndAlgHom_asHom R _ (endJonesWenzlObjEquiv (a : ℕ) ha r)).symm.trans
      (congrArg End.asHom hr)
  rw [endJonesWenzlObjEquiv_apply_asHom_f] at h0
  -- The object underlying the formal summand `X_a` is `of a` by definition.
  exact (h (a + 1) (by simp)).mul_left_eq_zero.1
    ((isLeftNegligible_smul_jonesWenzlHom_iff ha).1 h0)

/-- A property of objects of the quotient that is stable under retracts and finite products and
holds for `X_0, …, X_(n - 1)` holds for the image of every object `of m`, when `[1], …, [n]` are
units and `[n + 1] = 0`. -/
private theorem prop_quotient_of (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (h0 : qInt R δ (n + 1) = 0) (P : ObjectProperty (NegligibleQuotient R δ))
    [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts]
    (hP : ∀ a, P (quotientJonesWenzl h a)) (m : ℕ) :
    P ((toMonoidalQuotient (envelopeNegligibleIdeal R δ)).obj ((Karoubi.toEnvelope (TLCat R δ)).obj
      ((toKaroubi (TLCat R δ)).obj (of m)))) := by
  let Q := toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain hm | hm := lt_or_ge m n
  · -- Before the quotient is taken, `of m` is a summand of a biproduct of `X_0, …, X_m`.
    have hle : additiveClosure (⨁ jonesWenzlFamily m (isUnit_qInt_of_le hm.le h)) ≤
        P.inverseImage Q := additiveClosure_le_iff.2 <|
      (P.inverseImage Q).prop_of_isLimit_fan (biproduct.isLimit _) fun c ↦
        hP ⟨c, (Nat.lt_succ_iff.1 c.isLt).trans_lt hm⟩
    exact hle _ (additiveClosure_jonesWenzlFamily_toKaroubi_of m _)
  · -- The identity of `of (n + k)` is `f_n ▷ of k`, which is negligible, plus morphisms through
    -- fewer points. So in the quotient it factors through an object satisfying `P`.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [← tensorObj_of]
    let F := toKaroubi (TLCat R δ) ⋙ Karoubi.toEnvelope (TLCat R δ) ⋙ Q
    have hmemN := mem_negligibleIdeal_hom (leftNegligibleIdeal_eq_rightNegligibleIdeal (TLCat R δ))
      (f := jonesWenzlHom δ n)
    have hF : F.map (jonesWenzlHom δ n ▷ of k) = 0 :=
      toMonoidalQuotient_map_toEnvelope_map_eq_zero_iff.2 <| (mem_negligibleIdeal_hom _).1 <|
        MonoidalIdeal.whiskerRight_mem _ _ <|
          hmemN.2 ((isLeftNegligible_jonesWenzlHom_iff h).2 h0)
    have hmem := MorphismIdeal.le_def.1
      (ObjectProperty.factorIdeal_le_comap (Q := P) F fun Z hZ ↦ ih Z.as hZ) _
      (id_sub_jonesWenzlHom_whiskerRight_mem_factorIdeal (δ := δ) n k)
    rw [MorphismIdeal.mem_comap_hom, F.map_sub, hF, sub_zero, F.map_id] at hmem
    have : P.Nonempty := ⟨_, P.prop_zero⟩
    exact (P.factorsThrough_id_iff _).1 (P.factorsThrough_of_mem_factorIdeal hmem)

/-- **The Jones–Wenzl objects of the root-of-unity quotient**: over a local ring in which
`[1], …, [n]` are units and `[n + 1] = 0`, the images of `X_0, …, X_(n - 1)` in the quotient of the
Temperley–Lieb category by its negligible morphisms have only scalar endomorphisms, there are no
nonzero morphisms between distinct ones, and every object is a finite biproduct of them. -/
theorem isSplitSimpleFamily_quotientJonesWenzl [IsLocalRing R]
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (h0 : qInt R δ (n + 1) = 0) :
    IsSplitSimpleFamily R (quotientJonesWenzl h) := by
  let Q := toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  refine .of_forall_prop (bijective_algebraMap_end_quotientJonesWenzl h)
    (fun a b hab ↦ ⟨fun g g' ↦ ?_⟩) fun P _ _ hP Y ↦ ?_
  · have hz (f : quotientJonesWenzl h a ⟶ quotientJonesWenzl h b) : f = 0 := by
      obtain ⟨f, rfl⟩ := (Karoubi.toEnvelope (TLCat R δ) ⋙ Q).map_surjective f
      rw [jonesWenzlObj_hom_eq_zero (Fin.val_ne_of_ne hab) f, Functor.map_zero]
    exact (hz g).trans (hz g').symm
  · obtain ⟨Y⟩ := Y
    exact (P.inverseImage Q).prop_of_toEnvelope (fun X ↦ prop_quotient_of h h0 P hP X.as) Y

/-- **The truncated fusion rule**: if `[1], …, [n + 2]` are units and `[n + 3] = 0`, then
`X_(n + 1) ⊗ X_1 ≅ X_n` in the quotient. In the envelope the tensor product is
`X_n ⊞ X_(n + 2)`, and `X_(n + 2)` becomes zero in the quotient. -/
theorem nonempty_quotientJonesWenzl_last_tensor_one_iso
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) (h0 : qInt R δ (n + 2 + 1) = 0) :
    Nonempty (quotientJonesWenzl h ⟨n + 1, by lia⟩ ⊗ quotientJonesWenzl h ⟨1, by lia⟩ ≅
      quotientJonesWenzl h ⟨n, by lia⟩) := by
  let Q := toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  have := Q.isIso_map_biprod_fst_of_isZero
    ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj n (isUnit_qInt_of_le (by lia) h))) _
    ((isZero_toMonoidalQuotient_toEnvelope_jonesWenzlObj_iff h).2 h0)
  exact ⟨Functor.Monoidal.μIso Q _ _ ≪≫ Q.mapIso (clebschGordanIso n h) ≪≫
    asIso (Q.map biprod.fst)⟩

end CommRing

section Field

variable {K : Type u} [Field K] {δ : K} {n : ℕ}

/-- Over a field of any characteristic, if `[n + 1]` is the first quantum integer that vanishes at
`δ`, the images of `X_0, …, X_(n - 1)` are a split simple family of the quotient of the
Temperley–Lieb category by its negligible morphisms. -/
theorem isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq
    (h : quantumOrder δ = (n + 1 : ℕ)) :
    IsSplitSimpleFamily K (quotientJonesWenzl
      (isUnit_qInt_of_lt_quantumOrder (h ▸ Nat.cast_lt.2 n.lt_succ_self))) :=
  isSplitSimpleFamily_quotientJonesWenzl _ (qInt_eq_zero_of_quantumOrder_eq h)

/-- **The root-of-unity quotient is semisimple**: over a field of any characteristic, if `[n + 1]`
is the first quantum integer that vanishes at `δ`, then the quotient of the Temperley–Lieb category
by its negligible morphisms, with the abelian structure given by the split simple family
`X_0, …, X_(n - 1)`, is a finite semisimple category. -/
theorem isFiniteSemisimpleCategory_negligibleQuotient (h : quantumOrder δ = (n + 1 : ℕ)) :
    letI := (isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq h).abelian
    IsFiniteSemisimpleCategory (NegligibleQuotient K δ) :=
  letI := (isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq h).abelian
  (isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq h).isFiniteSemisimpleCategory

/-- **The simple objects of the root-of-unity quotient**: over a field of any characteristic, if
`[n + 1]` is the first quantum integer that vanishes at `δ`, an object of the quotient is simple
exactly when it is isomorphic to `X_a` for exactly one `a < n`. -/
theorem simple_iff_existsUnique_iso_quotientJonesWenzl (h : quantumOrder δ = (n + 1 : ℕ))
    (Y : NegligibleQuotient K δ) :
    Simple Y ↔ ∃! a, Nonempty (quotientJonesWenzl
      (isUnit_qInt_of_lt_quantumOrder (h ▸ Nat.cast_lt.2 n.lt_succ_self)) a ≅ Y) :=
  (isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq h).simple_iff_existsUnique_iso Y

/-- **The root-of-unity quotient has `n` simple objects up to isomorphism**, over a field of any
characteristic, if `[n + 1]` is the first quantum integer that vanishes at `δ`. -/
theorem card_simpleClasses_negligibleQuotient (h : quantumOrder δ = (n + 1 : ℕ)) :
    Nat.card (SimpleClasses (NegligibleQuotient K δ)) = n :=
  (Nat.card_congr (isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq
    h).simpleClassesEquiv).symm.trans (Nat.card_fin n)

end Field

end TauCeti.TLCat
