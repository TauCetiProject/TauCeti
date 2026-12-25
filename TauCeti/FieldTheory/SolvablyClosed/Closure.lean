/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbelRuffini
public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.FieldTheory.SolvablyClosed.Basic
import TauCeti.FieldTheory.AbelRuffini
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.Solvable.Basic

/-!
# The solvable closure

For an extension `E/F`, the **solvable closure** of `F` in `E` is the compositum of all finite
Galois subextensions of `E/F` with solvable Galois group. For `E = ℚ^alg` and `F = ℚ` it is the
maximal solvable extension `ℚ^sol` of `ℚ`.

If `E/F` is Galois and `E` is solvably closed, for instance separably closed, then the solvable
closure of `F` in `E` is solvably closed, and it is the smallest intermediate field with this
property. The first part says that extensions of prosolvable groups by prosolvable groups are
prosolvable: if `x : E` generates a solvable extension of the solvable closure `S`, then a term of
the derived series of `Gal(E/S)` fixes `x`. This term is normal in `Gal(E/F)`, so it fixes all
conjugates of `x` over `F`, and `x` lies in a finite solvable extension of `F`.

In characteristic zero, the solvable closure of `F` in an algebraic closure is the field of
elements that are solvable by radicals, Mathlib's `solvableByRad`. The definition here does not
mention radicals and also behaves well in positive characteristic, where Artin–Schreier extensions
are solvable but not radical.

## Main definitions

* `TauCeti.solvableClosure F E`: the compositum of the finite solvable Galois subextensions of
  `E/F`.

## Main results

* `TauCeti.isGalois_solvableClosure`: the solvable closure is Galois over `F`.
* `TauCeti.mem_solvableClosure_iff`, `TauCeti.mem_solvableClosure_iff_isSolvable_gal_minpoly`:
  an element lies in the solvable closure exactly when it lies in a finite solvable Galois
  subextension, or, for `E/F` Galois, when its minimal polynomial has solvable Galois group.
* `TauCeti.le_solvableClosure_iff`: a finite Galois subextension lies in the solvable closure
  exactly when its Galois group is solvable.
* `TauCeti.maximalAbelianExtension_le_solvableClosure`: the maximal abelian extension lies in the
  solvable closure.
* `TauCeti.isSolvablyClosed_solvableClosure`, `TauCeti.isLeast_solvableClosure`: the solvable
  closure in a solvably closed Galois extension is the smallest solvably closed intermediate field.
* `TauCeti.solvableClosure_eq_solvableByRad`: comparison with radicals in characteristic zero.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter XII, §1.
-/

public section

noncomputable section

open Module Polynomial IntermediateField

namespace TauCeti

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- The **solvable closure** of `F` in `E`: the compositum of all finite Galois subextensions of
`E/F` with solvable Galois group. -/
def solvableClosure : IntermediateField F E :=
  ⨆ L : {L : FiniteGaloisIntermediateField F E // Group.IsSolvable Gal(L/F)},
    (L : FiniteGaloisIntermediateField F E).toIntermediateField

/-- The solvable closure is the compositum of the finite solvable Galois subextensions. -/
theorem solvableClosure_def :
    solvableClosure F E =
      ⨆ L : {L : FiniteGaloisIntermediateField F E // Group.IsSolvable Gal(L/F)},
        (L : FiniteGaloisIntermediateField F E).toIntermediateField :=
  -- `(rfl)`, not `rfl`: keep the body opaque while exporting this equation across modules.
  (rfl)

/-- The solvable closure is a Galois extension of the base field. -/
instance isGalois_solvableClosure : IsGalois F (solvableClosure F E) := by
  rw [solvableClosure_def]
  exact ⟨⟩

variable {F E}

/-- A finite Galois subextension with solvable Galois group lies in the solvable closure. -/
theorem _root_.IntermediateField.le_solvableClosure (L : IntermediateField F E)
    [FiniteDimensional F L] [IsGalois F L] [Group.IsSolvable Gal(L/F)] :
    L ≤ solvableClosure F E :=
  le_iSup (fun L : {L : FiniteGaloisIntermediateField F E // Group.IsSolvable Gal(L/F)} ↦
    (L : FiniteGaloisIntermediateField F E).toIntermediateField) ⟨.mk L, ‹_›⟩

/-- An element lies in the solvable closure exactly when it lies in some finite Galois
subextension with solvable Galois group. -/
theorem mem_solvableClosure_iff {x : E} :
    x ∈ solvableClosure F E ↔
      ∃ L : FiniteGaloisIntermediateField F E, Group.IsSolvable Gal(L/F) ∧
        x ∈ L.toIntermediateField := by
  refine ⟨fun hx ↦ ?_, fun ⟨L, _, hx⟩ ↦ L.toIntermediateField.le_solvableClosure hx⟩
  have : Nonempty {L : FiniteGaloisIntermediateField F E // Group.IsSolvable Gal(L/F)} :=
    ⟨⊥, inferInstanceAs (Group.IsSolvable Gal((⊥ : IntermediateField F E)/F))⟩
  rw [solvableClosure_def, ← SetLike.mem_coe, coe_iSup_of_directed, Set.mem_iUnion] at hx
  · obtain ⟨⟨L, hL⟩, hx⟩ := hx
    exact ⟨L, hL, hx⟩
  · rintro ⟨K, _⟩ ⟨L, _⟩
    exact ⟨⟨K ⊔ L, isSolvable_sup K.toIntermediateField L.toIntermediateField⟩,
      le_sup_left (a := K.toIntermediateField), le_sup_right (a := K.toIntermediateField)⟩

/-- **A finite Galois subextension lies in the solvable closure exactly when its Galois group is
solvable.** -/
theorem le_solvableClosure_iff {L : IntermediateField F E} [FiniteDimensional F L]
    [IsGalois F L] : L ≤ solvableClosure F E ↔ Group.IsSolvable Gal(L/F) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ L.le_solvableClosure⟩
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F L
  obtain ⟨M, _, hM⟩ := mem_solvableClosure_iff.mp (h x.property)
  have hLM : L ≤ M.toIntermediateField := by
    rw [← lift_top (K := L), ← hx, lift_adjoin_simple]
    exact adjoin_simple_le_iff.mpr hM
  exact Group.isSolvable_of_surjective (f := (inclusion hLM).restrictNormalHom)
    (inclusion hLM).restrictNormalHom_surjective

/-- The maximal abelian extension lies in the solvable closure. -/
theorem maximalAbelianExtension_le_solvableClosure :
    maximalAbelianExtension F E ≤ solvableClosure F E := fun x hx ↦ by
  have hle : F⟮x⟯ ≤ maximalAbelianExtension F E := adjoin_simple_le_iff.mpr hx
  have : IsAbelianGalois F F⟮x⟯ := le_maximalAbelianExtension_iff.mp hle
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional <| isIntegral_iff.mp
    (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : maximalAbelianExtension F E))
  exact F⟮x⟯.le_solvableClosure (mem_adjoin_simple_self F x)

/-- The roots of a separable polynomial that splits in `E` and has solvable Galois group lie in a
finite solvable Galois subextension. -/
private theorem exists_rootSet_subset {p : F[X]} (hp : p.Separable) (hsol : Group.IsSolvable p.Gal)
    (hsplits : (p.map (algebraMap F E)).Splits) :
    ∃ L : FiniteGaloisIntermediateField F E, Group.IsSolvable Gal(L/F) ∧
      p.rootSet E ⊆ L.toIntermediateField := by
  have := adjoin_rootSet_isSplittingField hsplits
  have : IsGalois F (adjoin F (p.rootSet E)) := .of_separable_splitting_field hp
  have := IsSplittingField.finiteDimensional (adjoin F (p.rootSet E)) p
  exact ⟨.mk (adjoin F (p.rootSet E)), p.isSolvable_of_isSplittingField hsol, subset_adjoin F _⟩

/-- **For `E/F` Galois, an element lies in the solvable closure exactly when its minimal polynomial
has solvable Galois group.** -/
theorem mem_solvableClosure_iff_isSolvable_gal_minpoly [IsGalois F E] {x : E} :
    x ∈ solvableClosure F E ↔ Group.IsSolvable (minpoly F x).Gal := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨L, _, hL⟩ := mem_solvableClosure_iff.mp hx
    have : Fact ((minpoly F x).map (algebraMap F L)).Splits :=
      ⟨minpoly_eq (⟨x, hL⟩ : L.toIntermediateField) ▸ Normal.splits inferInstance _⟩
    exact Group.isSolvable_of_surjective (Gal.restrict_surjective (minpoly F x) L)
  · obtain ⟨L, hL, hroots⟩ :=
      exists_rootSet_subset (IsGalois.separable F x) h (IsGalois.splits F x)
    exact mem_solvableClosure_iff.mpr ⟨L, hL, hroots <| mem_rootSet.mpr
      ⟨minpoly.ne_zero (IsGalois.integral F x), minpoly.aeval F x⟩⟩

/-! ### The solvable closure is solvably closed -/

/-- If `x` lies in a finite solvable Galois extension of a normal subfield `S` of `E/F`, then a
subgroup of `Gal(E/S)` that is a term of its derived series, and is therefore normal in
`Gal(E/F)`, fixes the normal closure of `F(x)`. -/
private theorem exists_map_derivedSeries_le_fixingSubgroup [IsGalois F E]
    {S : IntermediateField F E} [Normal F S] {M : FiniteGaloisIntermediateField S E}
    [Group.IsSolvable Gal(M/S)] {x : E} (hx : x ∈ M.toIntermediateField) :
    ∃ n, (Subgroup.derivedSeries S.fixingSubgroup n).map S.fixingSubgroup.subtype ≤
      (FiniteGaloisIntermediateField.adjoin F {x}).fixingSubgroup := by
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable Gal(M/S)).solvable
  refine ⟨n, ?_⟩
  set D := (Subgroup.derivedSeries S.fixingSubgroup n).map S.fixingSubgroup.subtype
  have hD : D.Normal := inferInstance
  have hxD : x ∈ fixedField D := by
    rintro ⟨_, τ, hτ, rfl⟩
    let ψ : S.fixingSubgroup →* Gal(M/S) :=
      (AlgEquiv.restrictNormalHom M).comp (fixingSubgroupEquiv S).toMonoidHom
    have hψ : ψ τ = 1 := by
      rw [← Subgroup.mem_bot, ← hn]
      exact Subgroup.map_derivedSeries_le_derivedSeries ψ n (Subgroup.mem_map_of_mem ψ hτ)
    have hτx : (fixingSubgroupEquiv S τ).restrictNormal M = 1 := by
      simpa [ψ, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] using hψ
    simpa [hτx] using (AlgEquiv.restrictNormal_commutes (fixingSubgroupEquiv S τ) M ⟨x, hx⟩).symm
  rw [← le_fixedField_iff_le_fixingSubgroup, FiniteGaloisIntermediateField.adjoin_val,
    normalClosure_le_iff_of_normal]
  exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxD)

/-- **A solvable extension of the solvable closure is trivial**: an element of `E` that lies in a
finite solvable Galois extension of the solvable closure of `F` in `E` lies in the solvable
closure. -/
private theorem mem_solvableClosure_of_mem [IsGalois F E]
    {M : FiniteGaloisIntermediateField (solvableClosure F E) E}
    (hM : Group.IsSolvable Gal(M/solvableClosure F E)) {x : E} (hx : x ∈ M.toIntermediateField) :
    x ∈ solvableClosure F E := by
  set S := solvableClosure F E
  obtain ⟨n, hn⟩ := exists_map_derivedSeries_le_fixingSubgroup hx
  set L := FiniteGaloisIntermediateField.adjoin F {x}
  let r : Gal(E/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective E
  -- The image `A` of `Gal(E/S)` in `Gal(L/F)` is a solvable normal subgroup.
  let A : Subgroup Gal(L/F) := S.fixingSubgroup.map r
  have hA : A.Normal := .map inferInstance r hr
  have hAsol : Group.IsSolvable A := by
    refine ⟨n, ?_⟩
    rw [← Subgroup.map_derivedSeries_eq (r.subgroupMap_surjective S.fixingSubgroup) n, eq_bot_iff]
    rintro _ ⟨τ, hτ, rfl⟩
    refine Subgroup.mem_bot.mpr (Subtype.ext ?_)
    have : (τ : Gal(E/F)) ∈ r.ker := by
      rw [restrictNormalHom_ker]
      exact hn (Subgroup.mem_map_of_mem _ hτ)
    simpa using this
  -- Its fixed field `T` in `L` is contained in `S`, so `Gal(L/F) ⧸ A = Gal(T/F)` is solvable.
  let T : IntermediateField F L := fixedField A
  have : IsGalois F T := IsGalois.of_fixedField_normal_subgroup A
  have hTS : lift T ≤ S := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup S]
    intro τ
    have h := hy ⟨r τ, Subgroup.mem_map_of_mem r τ.property⟩
    exact (AlgEquiv.restrictNormal_commutes (τ : Gal(E/F)) L y).symm.trans (congrArg _ h)
  have : IsGalois F (lift T) := .of_algEquiv (liftAlgEquiv T)
  have : FiniteDimensional F (lift T) := (liftAlgEquiv T).toLinearEquiv.finiteDimensional
  have hT : Group.IsSolvable Gal(T/F) :=
    (liftAlgEquiv T).autCongr.isSolvable_congr.mpr (le_solvableClosure_iff.mp hTS)
  have : Group.IsSolvable Gal(L/F) :=
    Group.isSolvable_of_ker_le_range A.subtype (AlgEquiv.restrictNormalHom T) <| by
      rw [restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField,
        Subgroup.range_subtype]
  exact L.toIntermediateField.le_solvableClosure
    (FiniteGaloisIntermediateField.subset_adjoin F {x} rfl)

/-- **The solvable closure in a solvably closed Galois extension is solvably closed.** -/
theorem isSolvablyClosed_solvableClosure [IsGalois F E] (h : IsSolvablyClosed E) :
    IsSolvablyClosed (solvableClosure F E) := by
  refine isSolvablyClosed_iff.mpr fun p hp hsol ↦ ?_
  have hsplits := h.splits_map hp hsol
  obtain ⟨M, hM, hroots⟩ := exists_rootSet_subset hp hsol hsplits
  refine hsplits.of_splits_map _ fun a ha ↦ ?_
  exact ⟨⟨a, mem_solvableClosure_of_mem hM (hroots (by
    rwa [mem_rootSet', ← mem_aroots']))⟩, rfl⟩

/-- The solvable closure lies in every solvably closed intermediate field. -/
theorem solvableClosure_le {K : IntermediateField F E} (h : IsSolvablyClosed K) :
    solvableClosure F E ≤ K := by
  rw [solvableClosure_def]
  refine iSup_le fun ⟨L, _⟩ ↦ ?_
  obtain ⟨f⟩ := h.nonempty_algHom (F := F) L
  rw [← AlgHom.fieldRange_of_normal (K.val.comp f)]
  rintro _ ⟨y, rfl⟩
  exact (f y).property

/-- **The solvable closure in a solvably closed Galois extension is the smallest solvably closed
intermediate field.** -/
theorem isLeast_solvableClosure [IsGalois F E] (h : IsSolvablyClosed E) :
    IsLeast {K : IntermediateField F E | IsSolvablyClosed K} (solvableClosure F E) :=
  ⟨isSolvablyClosed_solvableClosure h, fun _ ↦ solvableClosure_le⟩

/-- A solvably closed field is its own solvable closure in every extension. -/
theorem IsSolvablyClosed.solvableClosure_eq_bot (h : IsSolvablyClosed F) :
    solvableClosure F E = ⊥ :=
  le_bot_iff.mp <| solvableClosure_le <| h.of_ringEquiv (botEquiv F E).symm.toRingEquiv

/-- In characteristic zero, the solvable closure of a field in its algebraic closure consists of
the elements that are solvable by radicals. -/
theorem solvableClosure_eq_solvableByRad [CharZero F] :
    solvableClosure F (AlgebraicClosure F) = solvableByRad F (AlgebraicClosure F) := by
  ext x
  rw [mem_solvableClosure_iff_isSolvable_gal_minpoly]
  refine ⟨fun h ↦ ?_, isSolvable_gal_minpoly⟩
  exact (isSolvable_gal_iff_forall_rootSet_mem_solvableByRad F _).mp h x <| mem_rootSet.mpr
    ⟨minpoly.ne_zero (IsGalois.integral F x), minpoly.aeval F x⟩

end TauCeti
