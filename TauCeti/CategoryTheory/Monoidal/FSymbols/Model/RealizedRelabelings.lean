/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Autoequivalence
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Relabelings realized by monoidal autoequivalences

Let `P` be F-symbols for the fusion rules `N` over a commutative ring `R`. An automorphism `σ` of
`N` need not come from an `R`-linear monoidal autoequivalence of the model of `P`: this depends on
`P` and not only on `N`. There is such an autoequivalence, sending `simple a` to an object
isomorphic to `simple (σ a)`, if and only if the relabeling `P.reindex σ` is gauge equivalent to
`P`. These automorphisms form a subgroup of the automorphisms of `N`, which is the image of the
stabilizer of `P` in the group of relabelings and gauges. For nontrivial `R`, sending an
autoequivalence to its permutation of the simple objects is a group homomorphism, whose range is
this subgroup. Over the zero ring all objects are isomorphic, so there an autoequivalence does not
determine a permutation.

The subgroup is `TauCeti.FSymbols.realizedRelabelings`, which is defined together with the group of
relabelings and gauges.

## Main definitions

* `TauCeti.FSymbols.Model.relabelingHom`: the homomorphism from the linear monoidal
  autoequivalences up to monoidal natural isomorphism to the automorphisms of the fusion rules, over
  a nontrivial ring.

## Main results

* `TauCeti.FSymbols.mem_realizedRelabelings_iff_exists_functor`: `σ` is in this subgroup if and only
  if it is induced by a linear monoidal autoequivalence of the model.
* `TauCeti.FSymbols.Model.relabelingHom_mk_eq_iff`: the homomorphism sends the class of `F` to `σ`
  if and only if `F (simple a) ≅ simple (σ a)` for all `a`.
* `TauCeti.FSymbols.Model.range_relabelingHom`: its range is the subgroup of realized relabelings.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Section 2.6, for
  the monoidal autoequivalences of the categories of graded vector spaces with an associator given
  by a `3`-cocycle.
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace TauCeti.FSymbols

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R]
  {N : FusionRules ι}

namespace Model

variable {P : FSymbols R N}

/-- Over a nontrivial ring, an autoequivalence that realizes a pair of a gauge and a relabeling
induces this relabeling on the simple objects, and no other one. -/
theorem Realizes.forall_nonempty_iso_iff [Nontrivial R] {x : N.RelabelingGaugeGroup R}
    {F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols}
    [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R] (h : Realizes x F)
    {σ : N.Equiv N} :
    (∀ a, Nonempty (F.obj (simple P.toPreFSymbols a) ≅ simple P.toPreFSymbols (σ a))) ↔
      x.right = σ := by
  obtain ⟨e, -⟩ := realizes_iff.1 h
  constructor
  · intro hσ
    ext a
    exact isSplitSimpleFamily_simple.eq_of_iso ((e a).symm ≪≫ (hσ a).some)
  · rintro rfl a
    exact ⟨e a⟩

variable (P)

/-- Over a nontrivial ring, the **permutation of the simple objects** by a linear monoidal
autoequivalence of the model, as a homomorphism to the automorphisms of the fusion rules. -/
def relabelingHom [Nontrivial R] :
    MonoidalAutoequivalenceClass.linearSubgroup (Model P.toPreFSymbols) R →* N.Equiv N :=
  (autoequivalenceHom P).liftOfSurjective (autoequivalenceHom_surjective P)
    ⟨SemidirectProduct.rightHom.domRestrict (MulAction.stabilizer (N.RelabelingGaugeGroup R) P),
      fun x hx ↦ by
        obtain ⟨η, hη⟩ := (mem_ker_autoequivalenceHom_iff P x).1 hx
        rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, ← hη, SemidirectProduct.rightHom_inl]⟩

/-- The autoequivalence given by a relabeling and a gauge induces this relabeling. -/
@[simp]
theorem relabelingHom_autoequivalenceHom [Nontrivial R]
    (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P) :
    relabelingHom P (autoequivalenceHom P x) = x.val.right :=
  ((autoequivalenceHom P).liftOfRightInverse_comp_apply _ _ _ x).trans <| by
    rw [MonoidHom.domRestrict_apply, SemidirectProduct.rightHom_eq_right]

/-- The homomorphism `relabelingHom` sends the class of `F` to `σ` if and only if
`F (simple a) ≅ simple (σ a)` for all `a`. -/
theorem relabelingHom_mk_eq_iff [Nontrivial R]
    (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols)
    [F.Monoidal] [F.IsEquivalence] [F.Linear R] {σ : N.Equiv N} :
    relabelingHom P ⟨.mk F, (MonoidalAutoequivalenceClass.mk_mem_linearSubgroup_iff_linear F).2
        inferInstance⟩ = σ ↔
      ∀ a, Nonempty (F.obj (simple P.toPreFSymbols a) ≅ simple P.toPreFSymbols (σ a)) := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  obtain ⟨x, hx⟩ := F.exists_relabelingGaugeGroup_realizes
  let y : MulAction.stabilizer (N.RelabelingGaugeGroup R) P :=
    ⟨x, MulAction.mem_stabilizer_iff.2 hx.smul_eq⟩
  rw [hx.forall_nonempty_iso_iff, ← relabelingHom_autoequivalenceHom P y]
  exact iff_of_eq (congrArg (fun z ↦ relabelingHom P z = σ)
    (Subtype.ext ((mk_eq_autoequivalenceHom_iff P y F).2 hx)))

/-- The range of `relabelingHom` is the subgroup of the realized relabelings. -/
theorem range_relabelingHom [Nontrivial R] :
    (relabelingHom P).range = P.realizedRelabelings := by
  rw [← MonoidHom.range_comp_of_surjective _ _ (autoequivalenceHom_surjective P),
    realizedRelabelings_def, ← MonoidHom.domRestrict_range]
  exact congrArg MonoidHom.range (MonoidHom.ext fun x ↦ by
    rw [MonoidHom.comp_apply, relabelingHom_autoequivalenceHom, MonoidHom.domRestrict_apply,
      SemidirectProduct.rightHom_eq_right])

end Model

/-- **Realization of relabelings.** An automorphism `σ` of the fusion rules is induced by a linear
monoidal autoequivalence `F` of the model of `P`, in the sense that `F (simple a) ≅ simple (σ a)`
for all `a`, if and only if `P.reindex σ` and `P` are gauge equivalent. Such an `F` is additive,
since it preserves finite products. Over the zero ring both conditions hold for every `σ`. -/
theorem mem_realizedRelabelings_iff_exists_functor {P : FSymbols R N} {σ : N.Equiv N} :
    σ ∈ P.realizedRelabelings ↔
      ∃ (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols) (_ : F.Monoidal) (_ : F.IsEquivalence)
        (_ : F.Linear R), ∀ a, Nonempty (F.obj (Model.simple P.toPreFSymbols a) ≅
          Model.simple P.toPreFSymbols (σ a)) := by
  constructor
  · intro hσ
    obtain ⟨x, hx, rfl⟩ := mem_realizedRelabelings_iff_exists_smul_eq.1 hσ
    obtain ⟨F, _, _, _, _, hF⟩ := Model.exists_realizes hx
    obtain ⟨e, -⟩ := Model.realizes_iff.1 hF
    exact ⟨F, inferInstance, inferInstance, inferInstance, fun a ↦ ⟨e a⟩⟩
  · rintro ⟨F, _, _, _, hF⟩
    cases subsingleton_or_nontrivial R
    · refine mem_realizedRelabelings_iff.2 ⟨1, ?_⟩
      ext a b c d x y
      exact Subsingleton.elim _ _
    · have : F.Additive := Functor.additive_of_preserves_binary_products F
      obtain ⟨x, hx⟩ := F.exists_relabelingGaugeGroup_realizes
      rw [← hx.forall_nonempty_iso_iff.1 hF]
      exact right_mem_realizedRelabelings hx.smul_eq

end TauCeti.FSymbols
