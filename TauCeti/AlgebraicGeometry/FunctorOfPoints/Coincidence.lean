/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
import TauCeti.RingTheory.TotallySplit
import TauCeti.RingTheory.Unramified.DualNumber

/-!
# Reduced coincidences of two maps of functors of points

Let `k` be a commutative ring, `W, X` presheaves on the algebraic affine site of `k`, so that
they assign sets `W(A)`, `X(A)` to commutative `k`-algebras `A`, and `u, c : W ⟶ X`. A
*coincidence* of `u` and `c` is a point `x ∈ W(A)` with `c x = u x`. The coincidences are
*reduced* if every coincidence with values in the dual numbers `k[ε]` is constant: it is the
image of its base point in `W(k)` under `k → k[ε]`. A finite set `s ⊆ W(k)` *lists* the
coincidences if they are reduced, every point of `s` is one, and every coincidence with values in
a field `K` comes from a point of `s` along `k → K`.

For the functors of points of schemes of finite type over an algebraically closed field, reduced
coincidences form a finite reduced subscheme, a finite set of rational points. Here this holds as
soon as `k` is an algebraically closed field, `X` is separated and finitely many étale charts of
`W` contain the field-valued coincidences.

## Main definitions and results

* `TauCeti.FunctorOfPoints.CoincidencesReduced u c`: the coincidences of `u` and `c` are reduced,
  characterized by `TauCeti.FunctorOfPoints.coincidencesReduced_iff` and applied by
  `TauCeti.FunctorOfPoints.CoincidencesReduced.map_eq`.
* `TauCeti.FunctorOfPoints.ListsCoincidences u c s`: the finite set `s ⊆ W(k)` lists the
  coincidences of `u` and `c`.
* `TauCeti.FunctorOfPoints.exists_listsCoincidences`: if `k` is algebraically closed, `X` is
  separated, the coincidences are reduced and finitely many étale charts of `W` contain all
  field-valued coincidences, then a finite set lists them. In the algebra `R` of a chart the
  coincidences are cut out by an ideal `J` (separatedness of `X`); the `k[ε]`-points of `R ⧸ J`
  are constant, so `R ⧸ J` is a finite product of copies of `k`
  (`TauCeti.isFiniteSplit_of_forall_dualNumber`), whose `k`-points give the finite set.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Hodge/FixedPointFormula.lean` (`New.Variety.ConstIfCoincident`,
`New.Variety.IsCoincidenceSet`, `New.Variety.exists_isCoincidenceSet`). There the proof chooses a
rational point on each minimal prime of `J` by the Nullstellensatz and shows by Nakayama's lemma
that it is the whole component; here the dual-number criterion for `R ⧸ J` replaces both steps.
-/

public section

open CategoryTheory Opposite CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

section Defs

variable {k : Type u} [CommRing k] {W X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}

/-- The coincidences of `u, c : W ⟶ X` are *reduced* if every coincidence with values in the
dual numbers `k[ε]` is constant: a point `x ∈ W(k[ε])` with `c x = u x` is the image of its base
point `W(π)(x) ∈ W(k)` under the inclusion `k → k[ε]`. -/
def CoincidencesReduced (u c : W ⟶ X) : Prop :=
  ∀ x : W.obj (op (op (sqZeroExt (.of k k) k))), c.app _ x = u.app _ x →
    W.map (sqZeroExtFst (.of k k) k ≫ sqZeroExtInl (.of k k) k).op.op x = x

/-- The coincidences of `u, c` are reduced if and only if every coincidence with values in `k[ε]`
is the image of its base point under `k → k[ε]`. -/
theorem coincidencesReduced_iff {u c : W ⟶ X} :
    CoincidencesReduced u c ↔ ∀ x : W.obj (op (op (sqZeroExt (.of k k) k))),
      c.app _ x = u.app _ x →
        W.map (sqZeroExtFst (.of k k) k ≫ sqZeroExtInl (.of k k) k).op.op x = x :=
  Iff.rfl

/-- A coincidence with values in `k[ε]` of maps with reduced coincidences is the image of its base
point under `k → k[ε]`. -/
theorem CoincidencesReduced.map_eq {u c : W ⟶ X} (h : CoincidencesReduced u c)
    {x : W.obj (op (op (sqZeroExt (.of k k) k)))} (hx : c.app _ x = u.app _ x) :
    W.map (sqZeroExtFst (.of k k) k ≫ sqZeroExtInl (.of k k) k).op.op x = x :=
  coincidencesReduced_iff.mp h x hx

/-- A finite set `s ⊆ W(k)` *lists* the coincidences of `u, c : W ⟶ X` if they are reduced, every
point of `s` is a coincidence, and every coincidence with values in a field `K` is the image of a
point of `s` under `k → K`. -/
structure ListsCoincidences (u c : W ⟶ X) (s : Finset (W.obj (op (op (.of k k))))) :
    Prop where
  /-- The coincidences are reduced. -/
  reduced : CoincidencesReduced u c
  /-- Every point of `s` is a coincidence. -/
  app_eq : ∀ w ∈ s, c.app _ w = u.app _ w
  /-- Every coincidence with values in a field comes from a point of `s`. -/
  exists_map_eq : ∀ K : CommAlgCat.{u} k, IsField K → ∀ x : W.obj (op (op K)),
    c.app _ x = u.app _ x → ∃ w ∈ s, W.map (ofHom (Algebra.ofId k K)).op.op w = x

end Defs

variable {k : Type u} [Field k] {W X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}

/-- **Reduced coincidences are listed by a finite set.** Let `k` be algebraically closed, `X`
separated and `u, c : W ⟶ X` with reduced coincidences. If the loci of finitely many étale
charts `a i` of `W`, of any dimensions `d i`, contain every coincidence with values in a field,
then a finite set of `k`-points of `W` lists the coincidences. -/
theorem exists_listsCoincidences [IsAlgClosed k] {u c : W ⟶ X}
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}))
    (hred : CoincidencesReduced u c) {ι : Type*} [Finite ι] {d : ι → ℕ}
    (a : ∀ i, EtaleChart W (d i))
    (hcover : ∀ K : CommAlgCat.{u} k, IsField K → ∀ x : W.obj (op (op K)),
      c.app _ x = u.app _ x → ∃ i, x ∈ (a i).locus.obj (op (op K))) :
    ∃ s, ListsCoincidences u c s := by
  -- In the chart `a i`, the coincidences are cut out by an ideal `J i` of its algebra.
  have hJ (i : ι) : ∃ J : Ideal (a i).R, ∀ ⦃B : CommAlgCat.{u} k⦄ (φ : (a i).R ⟶ B),
      c.app _ (W.map φ.op.op (a i).pt) = u.app _ (W.map φ.op.op (a i).pt) ↔
        J ≤ RingHom.ker φ.hom.toRingHom := by
    refine (Functor.isSeparated_iff.mp hX (c.app _ (a i).pt) (u.app _ (a i).pt)).imp
      fun J hJ B φ ↦ ?_
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hJ φ
  choose J hJ using hJ
  -- By `hred` and the chart, `(a i).R ⧸ J i` has constant `k[ε]`-points, so it is split.
  have hsplit (i : ι) : Algebra.IsFiniteSplit k ((a i).R ⧸ J i) := by
    refine isFiniteSplit_of_forall_dualNumber fun ψ ↦ ?_
    let φ : (a i).R ⟶ sqZeroExt (.of k k) k := ofHom (ψ.comp (Ideal.Quotient.mkₐ k (J i)))
    have hφ : J i ≤ RingHom.ker φ.hom.toRingHom := fun r hr ↦ by
      simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    have h : W.map (φ ≫ sqZeroExtFst (.of k k) k ≫ sqZeroExtInl (.of k k) k).op.op (a i).pt =
        W.map φ.op.op (a i).pt := by
      simpa using hred.map_eq ((hJ i φ).mpr hφ)
    refine Ideal.Quotient.algHom_ext k (AlgHom.ext fun r ↦ ?_)
    -- `h` is stated with `sqZeroExtInl`, the goal with `Algebra.ofId k (DualNumber k)`
    simpa [φ, TrivSqZeroExt.algebraMap_eq_inl] using
      (congrArg (fun f ↦ f.hom r) ((a i).map_injective h)).symm
  -- `s` collects the images of the `k`-points of the `(a i).R ⧸ J i`.
  let pt (p : Σ i, ((a i).R ⧸ J i) →ₐ[k] k) : W.obj (op (op (.of k k))) :=
    W.map (ofHom (p.2.comp (Ideal.Quotient.mkₐ k (J p.1)))).op.op (a p.1).pt
  refine ⟨(Set.finite_range pt).toFinset, hred, ?_, ?_⟩
  · -- A `k`-point of `(a i).R ⧸ J i` kills `J i`, so it gives a coincidence.
    rintro _ hw
    obtain ⟨⟨i, χ⟩, rfl⟩ := (Set.Finite.mem_toFinset _).mp hw
    exact (hJ i _).mpr fun r hr ↦ by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  · -- A field-valued coincidence comes from `φ` killing `J i`; it factors over a `k`-point.
    intro K hK x hx
    obtain ⟨i, hi⟩ := hcover K hK x hx
    obtain ⟨φ, rfl⟩ := (a i).mem_locus_obj_iff.mp hi
    have hφ : J i ≤ RingHom.ker φ.hom.toRingHom := (hJ i φ).mp hx
    have : IsDomain K := hK.isDomain
    obtain ⟨χ, hχ⟩ := (Ideal.Quotient.liftₐ (J i) φ.hom hφ).exists_eq_ofId_comp_of_isFiniteSplit
    refine ⟨pt ⟨i, χ⟩, (Set.Finite.mem_toFinset _).mpr ⟨_, rfl⟩, ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, ← op_comp]
    congr 3
    ext r
    simpa using (AlgHom.congr_fun hχ (Ideal.Quotient.mk (J i) r)).symm.trans
      ((Ideal.Quotient.liftₐ_apply _ _ _ _).trans (Ideal.Quotient.lift_mk _ _ _))

end TauCeti.FunctorOfPoints
