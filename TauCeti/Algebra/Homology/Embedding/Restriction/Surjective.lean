/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Boundary
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.Embedding.Restriction.Homology

/-!
# Restriction along surjective embeddings of complex shapes

An embedding of complex shapes `e : c.Embedding c'` which reflects the relations
(`ComplexShape.Embedding.IsRelIff`) and whose index map `e.f` is surjective identifies the two
shapes: it carries previous and next indices of `c` to those of `c'`
(`ComplexShape.Embedding.prev_f_of_surjective`, `ComplexShape.Embedding.next_f_of_surjective`).
So the restriction of a complex along `e` has, at every index `j`, the cycles and the homology of
the complex at `e.f j` (`HomologicalComplex.restrictionCyclesIsoOfSurjective`,
`HomologicalComplex.restrictionHomologyIsoOfSurjective`), compatibly with the classes of cycles
(`HomologicalComplex.homologyπ_restrictionHomologyIsoOfSurjective_hom`,
`HomologicalComplex.homologyπ_restrictionHomologyIsoOfSurjective_inv`), naturally in the complex
(`HomologicalComplex.cyclesMap_restrictionMap_restrictionCyclesIsoOfSurjective_hom`,
`HomologicalComplex.homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom`) and
sending the class of a cycle to the class of the same cycle
(`HomologicalComplex.liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom`). This
is Mathlib's `HomologicalComplex.restrictionHomologyIso`, whose compatibility hypotheses on
previous and next indices then hold at every index. It is the map in homology of the
identification of the short complexes of the restriction at `j` and of the complex at `e.f j`
(`HomologicalComplex.restrictionScIsoOfSurjective`,
`HomologicalComplex.homologyMap_restrictionScIsoOfSurjective_hom`). In particular, restriction
along such an embedding preserves and reflects quasi-isomorphisms
(`HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective`), and the restriction has
projective cycles, or cycles which split off, where the complex does
(`HomologicalComplex.projective_restriction_cycles_of_surjective`,
`HomologicalComplex.isSplitMono_restriction_iCycles_of_surjective`). Such embeddings are given by
bijections of indices compatible with the relations (`ComplexShape.Embedding.mk'`); they are used
to read a complex, or the pages of a spectral sequence, in other coordinates.

The renumbering `n ↦ n + k` of chain complexes indexed by `ℤ` is such an embedding
(`ComplexShape.embeddingDown'Add_f_surjective`). For it, the comparison is stated with the
transports `HomologicalComplex.XIsoOfEq` between degrees `n + k` and `n'` with `n + k = n'`
(`ChainComplex.restrictionAddHomologyIso`), so that it applies to the shifted complexes that
appear in long exact sequences, such as `n ↦ n + 2` and `n ↦ n - 2`. The maps in homology induced
by chain maps out of and into such a restriction are computed on classes of cycles
(`ChainComplex.liftCycles_homologyπ_restrictionAddHomologyIso_inv_homologyMap`,
`ChainComplex.liftCycles_homologyπ_homologyMap_restrictionAddHomologyIso_hom`).

## Main definitions

* `HomologicalComplex.restrictionScIsoOfSurjective`: the short complexes of a restriction along a
  surjective embedding of complex shapes.
* `HomologicalComplex.restrictionCyclesIsoOfSurjective`,
  `HomologicalComplex.restrictionHomologyIsoOfSurjective`: the cycles and the homology of a
  restriction along a surjective embedding of complex shapes.
* `ChainComplex.restrictionAddHomologyIso`: the homology of the restriction of a chain complex
  indexed by `ℤ` along `n ↦ n + k`, in degree `n`, is its homology in degree `n + k`.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  [e.IsRelIff]

/-- An embedding of complex shapes which is surjective and reflects the relations carries previous
indices to previous indices. -/
lemma prev_f_of_surjective (he : Function.Surjective e.f) (j : ι) :
    c'.prev (e.f j) = e.f (c.prev j) :=
  have : e.IsTruncLE := { mem_prev := fun {i' _} _ ↦ he i' }
  e.prev_f rfl

/-- An embedding of complex shapes which is surjective and reflects the relations carries next
indices to next indices. -/
lemma next_f_of_surjective (he : Function.Surjective e.f) (j : ι) :
    c'.next (e.f j) = e.f (c.next j) :=
  have : e.IsTruncGE := { mem_next := fun {_ k'} _ ↦ he k' }
  e.next_f rfl

end ComplexShape.Embedding

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff] (he : Function.Surjective e.f)

/-- The homology of the restriction of a complex along a surjective embedding of complex shapes
which reflects the relations is the homology of the complex at the corresponding index `j'`, the
image of `j`. -/
noncomputable def restrictionHomologyIsoOfSurjective (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restriction e).homology j ≅ K.homology j' :=
  K.restrictionHomologyIso e _ j _ rfl rfl rfl hj rfl
    (by rw [← hj, e.prev_f_of_surjective he j]) (by rw [← hj, e.next_f_of_surjective he j])

/-- The cycles of the restriction of a complex along a surjective embedding of complex shapes which
reflects the relations are the cycles of the complex at the corresponding index `j'`, the image of
`j`. -/
noncomputable def restrictionCyclesIsoOfSurjective (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restriction e).cycles j ≅ K.cycles j' :=
  K.restrictionCyclesIso e j _ rfl hj rfl (by rw [← hj, e.next_f_of_surjective he j])

/-- `restrictionCyclesIsoOfSurjective` is compatible with the inclusions of the cycles. -/
@[reassoc (attr := simp)]
lemma restrictionCyclesIsoOfSurjective_hom_iCycles (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restrictionCyclesIsoOfSurjective e he j j' hj).hom ≫ K.iCycles j' =
      (K.restriction e).iCycles j ≫ (K.restrictionXIso e hj).hom :=
  K.restrictionCyclesIso_hom_iCycles ..

/-- The inverse of `restrictionCyclesIsoOfSurjective` is compatible with the inclusions of the
cycles. -/
@[reassoc (attr := simp)]
lemma restrictionCyclesIsoOfSurjective_inv_iCycles (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restrictionCyclesIsoOfSurjective e he j j' hj).inv ≫ (K.restriction e).iCycles j =
      K.iCycles j' ≫ (K.restrictionXIso e hj).inv :=
  K.restrictionCyclesIso_inv_iCycles ..

/-- At the index `e.f j` itself, where `(K.restriction e).X j` is `K.X (e.f j)` by definition, the
inverse of `restrictionCyclesIsoOfSurjective` followed by the inclusion of the cycles of the
restriction is the inclusion of the cycles of `K`. Not `@[simp]`: `simp` rewrites the left-hand
side with `restrictionCyclesIsoOfSurjective_inv_iCycles` instead. -/
@[reassoc]
lemma restrictionCyclesIsoOfSurjective_inv_iCycles_self (K : HomologicalComplex C c') (j : ι)
    [K.HasHomology (e.f j)] [(K.restriction e).HasHomology j] :
    (K.restrictionCyclesIsoOfSurjective e he j _ rfl).inv ≫ (K.restriction e).iCycles j =
      K.iCycles (e.f j) := by
  -- `restrictionXIso` at `rfl` is `eqToIso rfl`, the identity
  rw [restrictionCyclesIsoOfSurjective_inv_iCycles, restrictionXIso, eqToIso_refl, Iso.refl_inv]
  exact Category.comp_id _

/-- `restrictionCyclesIsoOfSurjective` is compatible with the corestrictions of the differentials
to the cycles. -/
@[reassoc]
lemma toCycles_restrictionCyclesIsoOfSurjective_hom (K : HomologicalComplex C c') (i j : ι)
    (i' j' : ι') (hi : e.f i = i') (hj : e.f j = j') [K.HasHomology j']
    [(K.restriction e).HasHomology j] :
    (K.restriction e).toCycles i j ≫ (K.restrictionCyclesIsoOfSurjective e he j j' hj).hom =
      (K.restrictionXIso e hi).hom ≫ K.toCycles i' j' := by
  subst hi hj
  rw [← cancel_mono (K.iCycles _)]
  simp [restrictionXIso]

/-- The comparison `restrictionHomologyIsoOfSurjective` sends the class of a cycle to the class of
the corresponding cycle under `restrictionCyclesIsoOfSurjective`. -/
@[reassoc (attr := simp)]
lemma homologyπ_restrictionHomologyIsoOfSurjective_hom (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restriction e).homologyπ j ≫ (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      (K.restrictionCyclesIsoOfSurjective e he j j' hj).hom ≫ K.homologyπ j' :=
  K.homologyπ_restrictionHomologyIso_hom ..

/-- The inverse of `restrictionHomologyIsoOfSurjective` sends the class of a cycle to the class of
the corresponding cycle under `restrictionCyclesIsoOfSurjective`. -/
@[reassoc (attr := simp)]
lemma homologyπ_restrictionHomologyIsoOfSurjective_inv (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    K.homologyπ j' ≫ (K.restrictionHomologyIsoOfSurjective e he j j' hj).inv =
      (K.restrictionCyclesIsoOfSurjective e he j j' hj).inv ≫ (K.restriction e).homologyπ j :=
  K.homologyπ_restrictionHomologyIso_inv ..

include he in
/-- If the cycles of `K` at `j' = e.f j` are projective, then so are those of its restriction along
a surjective embedding of complex shapes at `j`. -/
lemma projective_restriction_cycles_of_surjective (K : HomologicalComplex C c') {j : ι} {j' : ι'}
    (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j]
    [Projective (K.cycles j')] : Projective ((K.restriction e).cycles j) :=
  Projective.of_iso (K.restrictionCyclesIsoOfSurjective e he j j' hj).symm inferInstance

include he in
/-- If the cycles of `K` split off at `j' = e.f j`, then so do those of its restriction along a
surjective embedding of complex shapes at `j`. -/
lemma isSplitMono_restriction_iCycles_of_surjective (K : HomologicalComplex C c') {j : ι}
    {j' : ι'} (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j]
    [IsSplitMono (K.iCycles j')] : IsSplitMono ((K.restriction e).iCycles j) := by
  have h := K.restrictionCyclesIsoOfSurjective_inv_iCycles e he j j' hj
  rw [Iso.inv_comp_eq] at h
  rw [h]
  infer_instance

/-- The comparison `restrictionCyclesIsoOfSurjective` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma cyclesMap_restrictionMap_restrictionCyclesIsoOfSurjective_hom
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) (j : ι) (j' : ι') (hj : e.f j = j')
    [K.HasHomology j'] [L.HasHomology j'] [(K.restriction e).HasHomology j]
    [(L.restriction e).HasHomology j] :
    cyclesMap (restrictionMap φ e) j ≫ (L.restrictionCyclesIsoOfSurjective e he j j' hj).hom =
      (K.restrictionCyclesIsoOfSurjective e he j j' hj).hom ≫ cyclesMap φ j' :=
  restrictionCyclesIso_hom_naturality φ e ..

/-- The comparison `restrictionHomologyIsoOfSurjective` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) (j : ι) (j' : ι') (hj : e.f j = j')
    [K.HasHomology j'] [L.HasHomology j'] [(K.restriction e).HasHomology j]
    [(L.restriction e).HasHomology j] :
    homologyMap (restrictionMap φ e) j ≫ (L.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom ≫ homologyMap φ j' :=
  restrictionHomologyIso_hom_naturality φ e ..

include he in
/-- Restriction along a surjective embedding of complex shapes which reflects the relations
preserves and reflects quasi-isomorphisms. -/
lemma quasiIso_restrictionMap_iff_of_surjective [CategoryWithHomology C]
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    QuasiIso (restrictionMap φ e) ↔ QuasiIso φ := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨fun h j' ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := he j'
    have hφ := homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom e he φ j _ rfl
    rw [← Iso.inv_comp_eq] at hφ
    rw [← hφ]
    infer_instance
  · have hφ := homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom e he φ j _ rfl
    rw [← Iso.eq_comp_inv] at hφ
    rw [hφ]
    infer_instance

/-- The comparison `restrictionHomologyIsoOfSurjective` on cycles: the class of a cycle `x` of the
restriction at `j` is sent to the class of the same cycle of the complex at `j' = e.f j`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom (K : HomologicalComplex C c')
    (j : ι) (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j]
    {A : C} (x : A ⟶ (K.restriction e).X j) (k : ι) (hk : c.next j = k)
    (hx : x ≫ (K.restriction e).d j k = 0) :
    (K.restriction e).liftCycles x k hk hx ≫ (K.restriction e).homologyπ j ≫
        (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      K.liftCycles (x ≫ (K.restrictionXIso e hj).hom) (e.f k)
          (by rw [← hj, ← hk, e.next_f_of_surjective he j])
          (by rw [← cancel_mono (K.restrictionXIso e (rfl : e.f k = e.f k)).inv, zero_comp,
            Category.assoc, Category.assoc, ← K.restriction_d_eq e hj rfl, hx]) ≫
        K.homologyπ j' := by
  rw [restrictionHomologyIsoOfSurjective, homologyπ_restrictionHomologyIso_hom,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j')]
  simp

/-- The short complex of the restriction of `K` at `j` is the short complex of `K` at `j' = e.f j`,
through the identifications `HomologicalComplex.restrictionXIso` of the three objects: Mathlib's
`HomologicalComplex.restriction.sc'Iso` at the previous and next indices, which `e` preserves. -/
noncomputable def restrictionScIsoOfSurjective (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') : (K.restriction e).sc j ≅ K.sc j' :=
  (K.restriction e).isoSc' _ j _ rfl rfl ≪≫
    restriction.sc'Iso K e _ j _ rfl hj rfl (by rw [← hj, e.prev_f_of_surjective he j])
      (by rw [← hj, e.next_f_of_surjective he j]) ≪≫
    (K.isoSc' _ j' _ (by rw [← hj, e.prev_f_of_surjective he j])
      (by rw [← hj, e.next_f_of_surjective he j])).symm

/-- On the middle objects, `restrictionScIsoOfSurjective` is `restrictionXIso`. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₂ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₂ = (K.restrictionXIso e hj).hom := by
  simp [restrictionScIsoOfSurjective]

/-- On the middle objects, the inverse of `restrictionScIsoOfSurjective` is the inverse of
`restrictionXIso`. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₂ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₂ = (K.restrictionXIso e hj).inv := by
  simp [restrictionScIsoOfSurjective]

/-- On the left objects, `restrictionScIsoOfSurjective` is `restrictionXIso` at the previous
indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₁ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₁ =
      (K.restrictionXIso e (by rw [← hj, e.prev_f_of_surjective he j])).hom := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the left objects, the inverse of `restrictionScIsoOfSurjective` is the inverse of
`restrictionXIso` at the previous indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₁ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₁ =
      (K.restrictionXIso e (by rw [← hj, e.prev_f_of_surjective he j])).inv := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the right objects, `restrictionScIsoOfSurjective` is `restrictionXIso` at the next
indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₃ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₃ =
      (K.restrictionXIso e (by rw [← hj, e.next_f_of_surjective he j])).hom := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the right objects, the inverse of `restrictionScIsoOfSurjective` is the inverse of
`restrictionXIso` at the next indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₃ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₃ =
      (K.restrictionXIso e (by rw [← hj, e.next_f_of_surjective he j])).inv := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- The map in homology of `restrictionScIsoOfSurjective` is the comparison
`restrictionHomologyIsoOfSurjective`. -/
@[simp]
lemma homologyMap_restrictionScIsoOfSurjective_hom (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    ShortComplex.homologyMap (K.restrictionScIsoOfSurjective e he j j' hj).hom =
      (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom := by
  rw [← cancel_epi ((K.restriction e).homologyπ j), restrictionHomologyIsoOfSurjective,
    homologyπ_restrictionHomologyIso_hom]
  refine (ShortComplex.homologyπ_naturality _).trans (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (K.iCycles j')]
  refine (ShortComplex.cyclesMap_i _).trans ?_
  -- `HomologicalComplex.iCycles` is defined as the `iCycles` of the short complex `sc`.
  rw [restrictionScIsoOfSurjective_hom_τ₂, restrictionCyclesIso_hom_iCycles,
    Iso.cancel_iso_hom_right, HomologicalComplex.iCycles]

end HomologicalComplex

namespace ComplexShape

/-- The renumbering `n ↦ n + k` of the shape `ComplexShape.down' a` is surjective. -/
lemma embeddingDown'Add_f_surjective {A : Type*} [AddCommGroup A] (a k : A) :
    Function.Surjective (embeddingDown'Add a k).f :=
  fun n ↦ ⟨n - k, by simp⟩

end ComplexShape

namespace ChainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (K : ChainComplex C ℤ) (k : ℤ)

/-- The differential of the restriction of `K` along the renumbering `n ↦ n + k`, from degree `n`
to degree `m`, is that of `K` from degree `n + k` to degree `m + k`. -/
lemma restriction_embeddingDown'Add_d (n m : ℤ) :
    (K.restriction (ComplexShape.embeddingDown'Add 1 k)).d n m = K.d (n + k) (m + k) :=
  (rfl)

/-- A morphism to `K_{n + k}` is a cycle of the restriction of `K` along `n ↦ n + k` in degree
`n` exactly when its transport to `K_{n'}`, for `n' = n + k`, is a cycle of `K` in degree `n'`. -/
lemma comp_restriction_embeddingDown'Add_d_eq_zero_iff {n n' m m' : ℤ} (hn : n + k = n')
    (hm : m + k = m') {A : C} (z : A ⟶ K.X (n + k)) :
    z ≫ (K.restriction (ComplexShape.embeddingDown'Add 1 k)).d n m = 0 ↔
      (z ≫ (K.XIsoOfEq hn).hom) ≫ K.d n' m' = 0 := by
  rw [restriction_embeddingDown'Add_d, Category.assoc, XIsoOfEq_hom_comp_d,
    ← K.d_comp_XIsoOfEq_hom hm, ← Category.assoc, ← cancel_mono (K.XIsoOfEq hm).hom, zero_comp]

variable {K k} in
/-- A chain map `φ` out of the restriction of `K` along `n ↦ n + k` sends a cycle of `K` in degree
`n' = n + k` to a cycle in degree `n`. -/
lemma comp_XIsoOfEq_hom_f_d_eq_zero {L : ChainComplex C ℤ}
    (φ : K.restriction (ComplexShape.embeddingDown'Add 1 k) ⟶ L) {n n' m m' : ℤ}
    (hn : n + k = n') (hm : m + k = m') {A : C} (z : A ⟶ K.X n') (hz : z ≫ K.d n' m' = 0) :
    (z ≫ (K.XIsoOfEq hn.symm).hom ≫ φ.f n) ≫ L.d n m = 0 := by
  have h := (K.comp_restriction_embeddingDown'Add_d_eq_zero_iff k hn hm
    (z ≫ (K.XIsoOfEq hn.symm).hom)).2 (by simpa using hz)
  rw [Category.assoc, Category.assoc, φ.comm, ← Category.assoc, ← Category.assoc, h, zero_comp]

variable {K k} in
/-- A chain map `φ` into the restriction of `K` along `n ↦ n + k` sends a cycle in degree `n` to a
cycle of `K` in degree `n' = n + k`. -/
lemma comp_f_XIsoOfEq_hom_d_eq_zero {L : ChainComplex C ℤ}
    (φ : L ⟶ K.restriction (ComplexShape.embeddingDown'Add 1 k)) {n n' m m' : ℤ}
    (hn : n + k = n') (hm : m + k = m') {A : C} (z : A ⟶ L.X n) (hz : z ≫ L.d n m = 0) :
    (z ≫ φ.f n ≫ (K.XIsoOfEq hn).hom) ≫ K.d n' m' = 0 := by
  have h := (K.comp_restriction_embeddingDown'Add_d_eq_zero_iff k hn hm (z ≫ φ.f n)).1
    (by rw [Category.assoc, φ.comm, reassoc_of% hz, zero_comp])
  rwa [Category.assoc z] at h

variable [CategoryWithHomology C]

/-- The homology of the restriction of `K` along the renumbering `n ↦ n + k` in degree `n` is the
homology of `K` in degree `n' = n + k`. -/
noncomputable def restrictionAddHomologyIso (n n' : ℤ) (hn : n + k = n') :
    (K.restriction (ComplexShape.embeddingDown'Add 1 k)).homology n ≅ K.homology n' :=
  K.restrictionHomologyIsoOfSurjective (ComplexShape.embeddingDown'Add 1 k)
    (ComplexShape.embeddingDown'Add_f_surjective 1 k) n n' hn

/-- The identification `restrictionAddHomologyIso` sends the class of a cycle `z` of the
restriction in degree `n` to the class of its transport to `K_{n'}`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionAddHomologyIso_hom {n n' : ℤ} (hn : n + k = n')
    {A : C} (z : A ⟶ K.X (n + k)) (m m' : ℤ) (hm : (ComplexShape.down ℤ).next n = m)
    (hm' : (ComplexShape.down ℤ).next n' = m')
    (hz : z ≫ (K.restriction (ComplexShape.embeddingDown'Add 1 k)).d n m = 0) :
    (K.restriction (ComplexShape.embeddingDown'Add 1 k)).liftCycles z m hm hz ≫
        (K.restriction (ComplexShape.embeddingDown'Add 1 k)).homologyπ n ≫
        (K.restrictionAddHomologyIso k n n' hn).hom =
      K.liftCycles (z ≫ (K.XIsoOfEq hn).hom) m' hm'
          ((K.comp_restriction_embeddingDown'Add_d_eq_zero_iff k hn (m' := m')
            (by simp at hm hm'; omega) z).1 hz) ≫ K.homologyπ n' :=
  -- `restrictionXIso` is an `eqToIso`, which agrees with `XIsoOfEq` by definition
  liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom
    (ComplexShape.embeddingDown'Add 1 k) (ComplexShape.embeddingDown'Add_f_surjective 1 k) K n n' hn
    z m hm hz

/-- The identification `restrictionAddHomologyIso` sends the class of a cycle `z` of `K` in
degree `n'` to the class of its transport to `K_{n + k}`, a cycle of the restriction in degree
`n`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionAddHomologyIso_inv {n n' : ℤ} (hn : n + k = n')
    {A : C} (z : A ⟶ K.X n') (m m' : ℤ) (hm : (ComplexShape.down ℤ).next n = m)
    (hm' : (ComplexShape.down ℤ).next n' = m') (hz : z ≫ K.d n' m' = 0) :
    K.liftCycles z m' hm' hz ≫ K.homologyπ n' ≫ (K.restrictionAddHomologyIso k n n' hn).inv =
      (K.restriction (ComplexShape.embeddingDown'Add 1 k)).liftCycles
          (z ≫ (K.XIsoOfEq hn.symm).hom) m hm
          ((K.comp_restriction_embeddingDown'Add_d_eq_zero_iff k hn (m' := m')
            (by simp at hm hm'; omega) _).2 (by simpa using hz)) ≫
        (K.restriction (ComplexShape.embeddingDown'Add 1 k)).homologyπ n := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    liftCycles_homologyπ_restrictionAddHomologyIso_hom (m' := m') (hm' := hm')]
  congr 1
  simp

variable {K} {L : ChainComplex C ℤ}

/-- The identification `restrictionAddHomologyIso` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionMap_restrictionAddHomologyIso_hom (φ : K ⟶ L) (n n' : ℤ)
    (hn : n + k = n') :
    homologyMap (restrictionMap φ (ComplexShape.embeddingDown'Add 1 k)) n ≫
        (L.restrictionAddHomologyIso k n n' hn).hom =
      (K.restrictionAddHomologyIso k n n' hn).hom ≫ homologyMap φ n' :=
  homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
    (ComplexShape.embeddingDown'Add 1 k) (ComplexShape.embeddingDown'Add_f_surjective 1 k) φ n n' hn

/-- The inverse of the identification `restrictionAddHomologyIso` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionAddHomologyIso_inv (φ : K ⟶ L) (n n' : ℤ) (hn : n + k = n') :
    homologyMap φ n' ≫ (L.restrictionAddHomologyIso k n n' hn).inv =
      (K.restrictionAddHomologyIso k n n' hn).inv ≫
        homologyMap (restrictionMap φ (ComplexShape.embeddingDown'Add 1 k)) n := by
  rw [Iso.comp_inv_eq, Category.assoc, homologyMap_restrictionMap_restrictionAddHomologyIso_hom,
    Iso.inv_hom_id_assoc]

variable {k}

/-- The map from the homology of `K` in degree `n' = n + k` to that of `L` in degree `n` induced by
a chain map `φ` out of the restriction of `K` along `n ↦ n + k` sends the class of a cycle to the
class of its image under `φ`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionAddHomologyIso_inv_homologyMap
    (φ : K.restriction (ComplexShape.embeddingDown'Add 1 k) ⟶ L) {n n' : ℤ} (hn : n + k = n')
    {A : C} (z : A ⟶ K.X n') (m m' : ℤ) (hm : (ComplexShape.down ℤ).next n = m)
    (hm' : (ComplexShape.down ℤ).next n' = m') (hz : z ≫ K.d n' m' = 0) :
    K.liftCycles z m' hm' hz ≫ K.homologyπ n' ≫ (K.restrictionAddHomologyIso k n n' hn).inv ≫
        homologyMap φ n =
      L.liftCycles (z ≫ (K.XIsoOfEq hn.symm).hom ≫ φ.f n) m hm
          (comp_XIsoOfEq_hom_f_d_eq_zero φ hn (by simp at hm hm'; omega) z hz) ≫
        L.homologyπ n := by
  rw [liftCycles_homologyπ_restrictionAddHomologyIso_inv_assoc K k hn z m m' hm hm' hz,
    homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]
  simp only [Category.assoc]

/-- The map from the homology of `L` in degree `n` to that of `K` in degree `n' = n + k` induced by
a chain map `φ` into the restriction of `K` along `n ↦ n + k` sends the class of a cycle to the
class of its image under `φ`. -/
@[reassoc]
lemma liftCycles_homologyπ_homologyMap_restrictionAddHomologyIso_hom
    (φ : L ⟶ K.restriction (ComplexShape.embeddingDown'Add 1 k)) {n n' : ℤ} (hn : n + k = n')
    {A : C} (z : A ⟶ L.X n) (m m' : ℤ) (hm : (ComplexShape.down ℤ).next n = m)
    (hm' : (ComplexShape.down ℤ).next n' = m') (hz : z ≫ L.d n m = 0) :
    L.liftCycles z m hm hz ≫ L.homologyπ n ≫ homologyMap φ n ≫
        (K.restrictionAddHomologyIso k n n' hn).hom =
      K.liftCycles (z ≫ φ.f n ≫ (K.XIsoOfEq hn).hom) m' hm'
          (comp_f_XIsoOfEq_hom_d_eq_zero φ hn (by simp at hm hm'; omega) z hz) ≫
        K.homologyπ n' := by
  rw [homologyπ_naturality_assoc, liftCycles_comp_cyclesMap_assoc,
    liftCycles_homologyπ_restrictionAddHomologyIso_hom K k hn _ m m' hm hm']
  simp only [Category.assoc]

end ChainComplex
