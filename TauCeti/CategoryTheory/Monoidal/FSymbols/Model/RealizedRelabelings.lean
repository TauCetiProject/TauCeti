/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Autoequivalence

/-!
# Relabelings realized by monoidal autoequivalences

Let `P` be F-symbols for the fusion rules `N` over a commutative ring `R`. An automorphism `σ` of
`N` need not come from an `R`-linear monoidal autoequivalence of the model of `P`: this depends on
`P` and not only on `N`. For nontrivial `R`, there is such an autoequivalence, sending `simple a` to
an object isomorphic to `simple (σ a)`, if and only if the relabeling `P.reindex σ` is gauge
equivalent to `P`. These automorphisms form a subgroup of the automorphisms of `N`, which is the
image of the stabilizer of `P` in the group of relabelings and gauges. Sending an autoequivalence to
its permutation of the simple objects is a group homomorphism, whose range is this subgroup.

## Main definitions

* `TauCeti.FSymbols.realizedRelabelings`: the subgroup of the automorphisms `σ` of the fusion rules
  for which `P.reindex σ` is gauge equivalent to `P`.
* `TauCeti.FSymbols.Model.relabelingHom`: the homomorphism from the linear monoidal
  autoequivalences up to monoidal natural isomorphism to the automorphisms of the fusion rules.

## Main results

* `TauCeti.FSymbols.mem_realizedRelabelings_iff_exists_functor`: `σ` is in this subgroup if and only
  if it is induced by a linear monoidal autoequivalence of the model.
* `TauCeti.FSymbols.Model.relabelingHom_mk_eq_iff`: the homomorphism sends the class of `F` to `σ`
  if and only if `F (simple a) ≅ simple (σ a)` for all `a`.
* `TauCeti.FSymbols.Model.range_relabelingHom`: its range is the subgroup of realized relabelings.
* `TauCeti.FSymbols.ofMulEquiv_mem_realizedRelabelings`: for the trivial F-symbols of a finite
  monoid, the automorphisms of the monoid are realized.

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

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {N : FusionRules ι}

section CommSemiring

variable [CommSemiring R]

/-- The **realized relabelings** of F-symbols `P`: the automorphisms `σ` of the fusion rules for
which `P.reindex σ` is gauge equivalent to `P`. They are the image of the stabilizer of `P` in the
group of relabelings and gauges. -/
def realizedRelabelings (P : FSymbols R N) : Subgroup (N.Equiv N) :=
  (MulAction.stabilizer (N.RelabelingGaugeGroup R) P).map SemidirectProduct.rightHom

/-- An automorphism `σ` of the fusion rules is realized if and only if a gauge carries `P.reindex σ`
to `P`. -/
theorem mem_realizedRelabelings_iff {P : FSymbols R N} {σ : N.Equiv N} :
    σ ∈ P.realizedRelabelings ↔ ∃ g : N.gaugeGroup R, g • P.reindex σ = P := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.left, hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, σ⟩, hg, rfl⟩

/-- An automorphism `σ` of the fusion rules is realized if and only if `P.reindex σ` is in the gauge
orbit of `P`. -/
theorem mem_realizedRelabelings_iff_mem_orbit {P : FSymbols R N} {σ : N.Equiv N} :
    σ ∈ P.realizedRelabelings ↔ P.reindex σ ∈ MulAction.orbit (N.gaugeGroup R) P := by
  rw [mem_realizedRelabelings_iff, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]

/-- For the trivial F-symbols of a finite monoid, the relabeling along every automorphism of the
monoid is realized. -/
theorem ofMulEquiv_mem_realizedRelabelings {M : Type u} [Monoid M] [Fintype M] [DecidableEq M]
    (e : MulAut M) :
    FusionRules.Equiv.ofMulEquiv e ∈ (ofMul R M).realizedRelabelings :=
  mem_realizedRelabelings_iff.2 ⟨1, by rw [one_smul, reindex_ofMul]⟩

end CommSemiring

variable [CommRing R]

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

variable (P) in
/-- The **permutation of the simple objects** by a linear monoidal autoequivalence of the model, as
a homomorphism to the automorphisms of the fusion rules. -/
def relabelingHom [Nontrivial R] :
    MonoidalAutoequivalenceClass.linearSubgroup (Model P.toPreFSymbols) R →* N.Equiv N :=
  (autoequivalenceHom P).liftOfSurjective (autoequivalenceHom_surjective P)
    ⟨SemidirectProduct.rightHom.comp (MulAction.stabilizer (N.RelabelingGaugeGroup R) P).subtype,
      fun x hx ↦ by
        obtain ⟨η, hη⟩ := (mem_ker_autoequivalenceHom_iff P x).1 hx
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply, ← hη,
          SemidirectProduct.rightHom_inl]⟩

/-- The autoequivalence given by a relabeling and a gauge induces this relabeling. -/
@[simp]
theorem relabelingHom_autoequivalenceHom [Nontrivial R]
    (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P) :
    relabelingHom P (autoequivalenceHom P x) = x.val.right :=
  (autoequivalenceHom P).liftOfRightInverse_comp_apply _ _ _ x

/-- The homomorphism `relabelingHom` sends the class of `F` to `σ` if and only if
`F (simple a) ≅ simple (σ a)` for all `a`. -/
theorem relabelingHom_mk_eq_iff [Nontrivial R]
    (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols)
    [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R] {σ : N.Equiv N} :
    relabelingHom P ⟨.mk F, (MonoidalAutoequivalenceClass.mk_mem_linearSubgroup_iff F).2
        ⟨inferInstance, inferInstance⟩⟩ = σ ↔
      ∀ a, Nonempty (F.obj (simple P.toPreFSymbols a) ≅ simple P.toPreFSymbols (σ a)) := by
  obtain ⟨x, hx⟩ := F.exists_relabelingGaugeGroup_realizes
  let y : MulAction.stabilizer (N.RelabelingGaugeGroup R) P :=
    ⟨x, MulAction.mem_stabilizer_iff.2 hx.smul_eq⟩
  rw [hx.forall_nonempty_iso_iff, ← relabelingHom_autoequivalenceHom y]
  exact iff_of_eq (congrArg (fun z ↦ relabelingHom P z = σ)
    (Subtype.ext ((mk_eq_autoequivalenceHom_iff P y F).2 hx)))

/-- The range of `relabelingHom` is the subgroup of the realized relabelings. -/
theorem range_relabelingHom [Nontrivial R] :
    (relabelingHom P).range = P.realizedRelabelings := by
  ext σ
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := autoequivalenceHom_surjective P y
    exact ⟨x.val, x.property, (relabelingHom_autoequivalenceHom x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨autoequivalenceHom P ⟨x, hx⟩, relabelingHom_autoequivalenceHom _⟩

end Model

/-- **Realization of relabelings.** Over a nontrivial ring, an automorphism `σ` of the fusion rules
is induced by a linear monoidal autoequivalence `F` of the model of `P`, in the sense that
`F (simple a) ≅ simple (σ a)` for all `a`, if and only if `P.reindex σ` and `P` are gauge
equivalent. -/
theorem mem_realizedRelabelings_iff_exists_functor [Nontrivial R] {P : FSymbols R N}
    {σ : N.Equiv N} : σ ∈ P.realizedRelabelings ↔
      ∃ (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols) (_ : F.Monoidal) (_ : F.IsEquivalence)
        (_ : F.Additive) (_ : F.Linear R),
          ∀ a, Nonempty (F.obj (Model.simple P.toPreFSymbols a) ≅
            Model.simple P.toPreFSymbols (σ a)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨F, _, _, _, _, hF⟩ := Model.exists_realizes (MulAction.mem_stabilizer_iff.1 hx)
    exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
      hF.forall_nonempty_iso_iff.2 rfl⟩
  · rintro ⟨F, _, _, _, _, hF⟩
    obtain ⟨x, hx⟩ := F.exists_relabelingGaugeGroup_realizes
    exact ⟨x, MulAction.mem_stabilizer_iff.2 hx.smul_eq, hx.forall_nonempty_iso_iff.1 hF⟩

end TauCeti.FSymbols
