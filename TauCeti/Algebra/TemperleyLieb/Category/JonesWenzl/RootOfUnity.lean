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
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Generation

/-!
# The semisimple quotient of the Temperley–Lieb category at a root of unity

The negligible morphisms of the Temperley–Lieb category `TLCat R δ` form a tensor ideal
(`TauCeti.TLCat.negligibleIdeal`), which extends to the additive and idempotent envelope
`Karoubi (Mat_ (TLCat R δ))`. This file describes the quotient of the envelope by this ideal when
`[1], …, [n]` are units and `[n + 1] = 0`, in terms of the images of the objects `X_0, …, X_(n - 1)`
cut out by the Jones–Wenzl projections `f_0, …, f_(n - 1)`.

Over a local ring these images form a split simple family: they have only scalar endomorphisms,
there are no nonzero morphisms between distinct ones, and every object is a finite biproduct of
them. Over a field, of any characteristic, the condition says that `[n + 1]` is the first quantum
integer that vanishes. The quotient is then semisimple, with exactly these `n` simple objects.

The proof has two steps, which work over every commutative ring.

* In the quotient, every object is a direct summand of a finite biproduct of `X_0, …, X_(n - 1)`. It
  is enough to show this for the objects `of m`. The morphisms of `TLCat R δ` that factor in the
  quotient through such a direct summand form an ideal. It contains `f_m` for `m < n`, and
  `f_n ▷ of k`, which is negligible, for every `k`. So it contains every morphism, by
  `TauCeti.TLCat.eq_top_of_jonesWenzlHom_whiskerRight_mem`, and in particular the identity of
  `of m`.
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
* `TauCeti.TLCat.subsingleton_quotientJonesWenzl_hom`: there are no nonzero morphisms between
  distinct ones, over every commutative ring.
* `TauCeti.TLCat.nonempty_quotientJonesWenzl_zero_iso_tensorUnit`: the image of `X_0` is the tensor
  unit.
* `TauCeti.TLCat.isSplitSimpleFamily_quotientJonesWenzl`: over a local ring, the images of
  `X_0, …, X_(n - 1)` form a split simple family of the quotient. So over a field the quotient is an
  abelian category, by `TauCeti.IsSplitSimpleFamily.abelian`.
* `TauCeti.TLCat.isFiniteSemisimpleCategory_negligibleQuotient`: over a field the quotient is finite
  semisimple.
* `TauCeti.TLCat.simple_iff_existsUnique_iso_quotientJonesWenzl` and
  `TauCeti.TLCat.card_simpleClasses_negligibleQuotient`: over a field, the classification of the
  simple objects, and their number `n`.

The tensor products of these objects are computed in
`TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.TruncatedFusion`.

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
  (negligibleIdeal R δ).mat.karoubi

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
    mem_negligibleIdeal_iff_isLeftNegligible]

/-- When `[1], …, [n]` are units, the image of `X_n` in the quotient is zero exactly when
`[n + 1] = 0`. -/
theorem isZero_toMonoidalQuotient_toEnvelope_jonesWenzlObj_iff
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    IsZero ((toMonoidalQuotient (envelopeNegligibleIdeal R δ)).obj
      ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj n h))) ↔ qInt R δ (n + 1) = 0 := by
  rw [MorphismIdeal.isZero_quotientFunctor_obj_iff, ← CategoryTheory.Functor.map_id,
    MonoidalIdeal.toEnvelope_map_mem_iff, Karoubi.id_f]
  -- The idempotent of the formal summand `X_n` is `f_n` by definition (`jonesWenzlObj_p`).
  exact jonesWenzlHom_mem_negligibleIdeal_iff h

/-- **The endomorphisms of `X_a` in the quotient are the scalars**, for `a < n`, when `[1], …, [n]`
are units. -/
theorem bijective_algebraMap_end_quotientJonesWenzl
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (a : Fin n) :
    Function.Bijective (algebraMap R (End (quotientJonesWenzl h a))) := by
  let F := Karoubi.toEnvelope (TLCat R δ) ⋙ toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  have ha := isUnit_qInt_of_le a.isLt.le h
  -- The equivalence `R ≃ End X_a` before the quotient is taken, followed by the functor.
  let φ : R →ₐ[R] End (quotientJonesWenzl h a) :=
    (F.mapEndAlgHom R (jonesWenzlObj a ha)).comp (endJonesWenzlObjEquiv (a : ℕ) ha : R →ₐ[R] _)
  refine bijective_algebraMap_of_linearMap φ.toLinearMap
    ⟨(injective_iff_map_eq_zero φ).2 fun r hr ↦ ?_,
      ((F.mapEndAlgHom_surjective_iff R _).2 F.map_surjective).comp
        (endJonesWenzlObjEquiv (a : ℕ) ha).surjective⟩
  have h0 := toMonoidalQuotient_map_toEnvelope_map_eq_zero_iff.1 <|
    (F.mapEndAlgHom_asHom R _ (endJonesWenzlObjEquiv (a : ℕ) ha r)).symm.trans
      (congrArg End.asHom hr)
  rw [endJonesWenzlObjEquiv_apply_asHom_f] at h0
  -- The object underlying the formal summand `X_a` is `of a` by definition.
  exact (h (a + 1) (by simp)).mul_left_eq_zero.1
    ((isLeftNegligible_smul_jonesWenzlHom_iff ha).1 h0)

/-- **There are no nonzero morphisms between `X_a` and `X_b` in the quotient**, for distinct
`a, b < n`, when `[1], …, [n]` are units. -/
theorem subsingleton_quotientJonesWenzl_hom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    {a b : Fin n} (hab : a ≠ b) :
    Subsingleton (quotientJonesWenzl h a ⟶ quotientJonesWenzl h b) := by
  have := subsingleton_of_forall_eq _ (jonesWenzlObj_hom_eq_zero (Fin.val_ne_of_ne hab)
    (ha := isUnit_qInt_of_le a.isLt.le h) (hb := isUnit_qInt_of_le b.isLt.le h))
  exact (Karoubi.toEnvelope (TLCat R δ) ⋙
    toMonoidalQuotient (envelopeNegligibleIdeal R δ)).map_surjective.subsingleton

/-- The image of `X_0` in the quotient is the tensor unit. -/
theorem nonempty_quotientJonesWenzl_zero_iso_tensorUnit
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (hn : 0 < n) :
    Nonempty (quotientJonesWenzl h ⟨0, hn⟩ ≅ 𝟙_ (NegligibleQuotient R δ)) := by
  let K := Karoubi.toEnvelope (TLCat R δ)
  let Q := toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  -- The index `((⟨0, hn⟩ : Fin n) : ℕ)` is `0` by definition.
  exact ⟨Q.mapIso (K.mapIso (eqToIso (jonesWenzlObj_zero _)) ≪≫ (Functor.Monoidal.εIso K).symm) ≪≫
    (Functor.Monoidal.εIso Q).symm⟩

/-- A property of objects of the quotient that is stable under retracts and finite products and
holds for `X_0, …, X_(n - 1)` holds for the image of every object `of m`, when `[1], …, [n]` are
units and `[n + 1] = 0`. -/
private theorem prop_quotient_of (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (h0 : qInt R δ (n + 1) = 0) (P : ObjectProperty (NegligibleQuotient R δ))
    [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts]
    (hP : ∀ a, P (quotientJonesWenzl h a)) (m : ℕ) :
    P ((toMonoidalQuotient (envelopeNegligibleIdeal R δ)).obj ((Karoubi.toEnvelope (TLCat R δ)).obj
      ((toKaroubi (TLCat R δ)).obj (of m)))) := by
  let G := Karoubi.toEnvelope (TLCat R δ) ⋙ toMonoidalQuotient (envelopeNegligibleIdeal R δ)
  let F := toKaroubi (TLCat R δ) ⋙ G
  -- The morphisms of `TLCat R δ` that factor in the quotient through an object satisfying `P`.
  have hI : P.factorIdeal.comap F = ⊤ := by
    refine eq_top_of_jonesWenzlHom_whiskerRight_mem fun m ↦ ?_
    obtain hm | hm := lt_or_ge m n
    · -- The projection `f_m` factors through `X_m`.
      refine ⟨m, 0, rfl, ?_⟩
      let X := jonesWenzlObj m (isUnit_qInt_of_le hm.le h)
      have hX := P.comp_mem_factorIdeal (hP ⟨m, hm⟩) (G.map X.decompId_p) (G.map X.decompId_i)
      rw [← G.map_comp, ← Karoubi.decomp_p] at hX
      -- The idempotent of `X_m` is `f_m` by definition (`jonesWenzlObj_p`).
      rw [whiskerRight_of_zero]
      exact (MorphismIdeal.mem_comap_hom _ F).2 hX
    · -- The morphism `f_n ▷ of k` is negligible.
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      refine ⟨n, k, rfl, ?_⟩
      have hF : F.map (jonesWenzlHom δ n ▷ of k) = 0 :=
        toMonoidalQuotient_map_toEnvelope_map_eq_zero_iff.2 <|
          mem_negligibleIdeal_iff_isLeftNegligible.1 <|
            MonoidalIdeal.whiskerRight_mem _ _ ((jonesWenzlHom_mem_negligibleIdeal_iff h).2 h0)
      rw [MorphismIdeal.mem_comap_hom, hF]
      exact zero_mem _
  have hid : 𝟙 (of m) ∈ (P.factorIdeal.comap F).hom (of m) (of m) := hI ▸ MorphismIdeal.mem_top _
  have : P.Nonempty := ⟨_, P.prop_zero⟩
  rwa [MorphismIdeal.mem_comap_hom, F.map_id, P.mem_factorIdeal_iff, P.factorsThrough_id_iff] at hid

/-- **The Jones–Wenzl objects of the root-of-unity quotient**: over a local ring in which
`[1], …, [n]` are units and `[n + 1] = 0`, the images of `X_0, …, X_(n - 1)` in the quotient of the
Temperley–Lieb category by its negligible morphisms have only scalar endomorphisms, there are no
nonzero morphisms between distinct ones, and every object is a finite biproduct of them. -/
theorem isSplitSimpleFamily_quotientJonesWenzl [IsLocalRing R]
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (h0 : qInt R δ (n + 1) = 0) :
    IsSplitSimpleFamily R (quotientJonesWenzl h) := by
  refine .of_forall_prop (bijective_algebraMap_end_quotientJonesWenzl h)
    (fun a b hab ↦ subsingleton_quotientJonesWenzl_hom h hab) fun P _ _ hP Y ↦ ?_
  obtain ⟨Y⟩ := Y
  exact (P.inverseImage (toMonoidalQuotient (envelopeNegligibleIdeal R δ))).prop_of_toEnvelope
    (fun X ↦ prop_quotient_of h h0 P hP X.as) Y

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
  Nat.card_eq_of_equiv_fin
    (isSplitSimpleFamily_quotientJonesWenzl_of_quantumOrder_eq h).simpleClassesEquiv.symm

end Field

end TauCeti.TLCat
