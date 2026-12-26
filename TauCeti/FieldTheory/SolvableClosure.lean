/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbelRuffini
public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.FieldTheory.SolvablyClosed
import TauCeti.FieldTheory.AbelRuffini
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.SplittingField.Basic
import TauCeti.GroupTheory.Solvable.Basic

/-!
# The solvable closure

For an extension `E/F`, the **solvable closure** of `F` in `E` is the compositum of all finite
Galois subextensions of `E/F` with solvable Galois group. It contains every Galois subextension with
solvable group, finite or not. For `E = ℚ^alg` and `F = ℚ` it is the
maximal solvable extension `ℚ^sol` of `ℚ`.

If `E` is solvably closed, for instance separably closed, then the solvable closure of `F` in `E` is
solvably closed, and it is the smallest intermediate field with this property. It does not depend on
`E`, so for the first part one may take `E/F` normal. The first part then says that extensions of
prosolvable groups by prosolvable groups are prosolvable: if `x : E` generates a solvable extension
of the solvable closure `S`, then a term of the derived series of `Gal(E/S)` fixes `x`. This term is
normal in `Gal(E/F)`, so it fixes all conjugates of `x` over `F`, and `x` lies in a finite solvable
extension of `F`.

In characteristic zero, the solvable closure of `F` in a solvably closed field is the field of
elements that are solvable by radicals, Mathlib's `solvableByRad`. The definition here does not
mention radicals and also behaves well in positive characteristic, where Artin–Schreier extensions
are solvable but need not be radical.

## Main definitions

* `TauCeti.solvableClosure F E`: the compositum of the finite solvable Galois subextensions of
  `E/F`.

## Main results

* `TauCeti.isGalois_solvableClosure`: the solvable closure is Galois over `F`.
* `TauCeti.mem_solvableClosure_iff`, `TauCeti.mem_solvableClosure_iff_isSolvable_gal_minpoly`:
  an element lies in the solvable closure exactly when it lies in a finite solvable Galois
  subextension, or, for a separable element whose minimal polynomial splits in `E`, when this
  polynomial has solvable Galois group. For every element of `E`,
  `TauCeti.isSolvable_gal_minpoly_of_mem_solvableClosure` gives one direction.
* `IntermediateField.le_solvableClosure`: every Galois subextension with solvable Galois group,
  finite or not, lies in the solvable closure.
* `TauCeti.le_solvableClosure_iff`: a finite Galois subextension lies in the solvable closure
  exactly when its Galois group is solvable.
* `TauCeti.maximalAbelianExtension_le_solvableClosure`: the maximal abelian extension lies in the
  solvable closure.
* `TauCeti.solvableClosure_solvableClosure_eq_bot`: in a normal extension `E/F`, the solvable
  closure has no nontrivial finite solvable Galois extension inside `E`.
* `TauCeti.solvableClosure.map_le_of_algHom`, `TauCeti.solvableClosure.map_eq_of_algEquiv`:
  embeddings of extensions map the solvable closure into the solvable closure, and isomorphisms map
  it onto the solvable closure.
* `TauCeti.solvableClosure.map_eq_of_isSolvablyClosed`: the solvable closure in a solvably closed
  extension does not depend on that extension.
* `TauCeti.isSolvablyClosed_solvableClosure`, `TauCeti.isLeast_solvableClosure`: the solvable
  closure in a solvably closed extension is the smallest solvably closed intermediate field.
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

/-- A subextension that is `F`-isomorphic to a finite solvable Galois extension of `F` lies in the
solvable closure. -/
private theorem le_solvableClosure_of_algEquiv {L : Type*} [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] [Group.IsSolvable Gal(L/F)] {K : IntermediateField F E}
    (e : L ≃ₐ[F] K) : K ≤ solvableClosure F E := by
  have : IsGalois F K := .of_algEquiv e
  have : FiniteDimensional F K := e.toLinearEquiv.finiteDimensional
  have : Group.IsSolvable Gal(K/F) := e.autCongr.isSolvable_congr.mp inferInstance
  rw [solvableClosure_def]
  exact le_iSup (fun L : {L : FiniteGaloisIntermediateField F E // Group.IsSolvable Gal(L/F)} ↦
    (L : FiniteGaloisIntermediateField F E).toIntermediateField) ⟨.mk K, ‹_›⟩

/-- **A Galois subextension with solvable Galois group, finite or not, lies in the solvable
closure.** -/
theorem _root_.IntermediateField.le_solvableClosure (L : IntermediateField F E)
    [IsGalois F L] [Group.IsSolvable Gal(L/F)] : L ≤ solvableClosure F E := fun x hx ↦ by
  -- `x` lies in a finite Galois subextension `M` of `L/F`, whose group is a quotient of `Gal(L/F)`.
  let M := FiniteGaloisIntermediateField.adjoin F {(⟨x, hx⟩ : L)}
  have hxM : (⟨x, hx⟩ : L) ∈ M.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin F {(⟨x, hx⟩ : L)} rfl
  have : Group.IsSolvable Gal(M/F) :=
    Group.isSolvable_of_surjective (AlgEquiv.restrictNormalHom_surjective (K₁ := M) L)
  exact le_solvableClosure_of_algEquiv (liftAlgEquiv M.toIntermediateField) ((mem_lift _).mpr hxM)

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
    maximalAbelianExtension F E ≤ solvableClosure F E :=
  (maximalAbelianExtension F E).le_solvableClosure

/-- The minimal polynomial of an element of the solvable closure has solvable Galois group. -/
theorem isSolvable_gal_minpoly_of_mem_solvableClosure {x : E} (hx : x ∈ solvableClosure F E) :
    Group.IsSolvable (minpoly F x).Gal := by
  obtain ⟨L, _, hL⟩ := mem_solvableClosure_iff.mp hx
  have : Fact ((minpoly F x).map (algebraMap F L)).Splits :=
    ⟨minpoly_eq (⟨x, hL⟩ : L.toIntermediateField) ▸ Normal.splits inferInstance _⟩
  exact Group.isSolvable_of_surjective (Gal.restrict_surjective (minpoly F x) L)

/-- **A separable element whose minimal polynomial splits in `E` lies in the solvable closure
exactly when its minimal polynomial has solvable Galois group.** For `E/F` Galois, the two
hypotheses are `IsGalois.separable F x` and `IsGalois.splits F x`. -/
theorem mem_solvableClosure_iff_isSolvable_gal_minpoly {x : E} (hsep : IsSeparable F x)
    (hsplits : ((minpoly F x).map (algebraMap F E)).Splits) :
    x ∈ solvableClosure F E ↔ Group.IsSolvable (minpoly F x).Gal := by
  refine ⟨isSolvable_gal_minpoly_of_mem_solvableClosure, fun h ↦ ?_⟩
  obtain ⟨L, hL, hroots⟩ := exists_isSolvable_rootSet_subset hsep h hsplits
  exact mem_solvableClosure_iff.mpr ⟨L, hL, hroots <| mem_rootSet.mpr
    ⟨minpoly.ne_zero hsep.isIntegral, minpoly.aeval F x⟩⟩

/-- An `F`-embedding of `E` into `K` maps the solvable closure of `F` in `E` into the solvable
closure of `F` in `K`. -/
theorem solvableClosure.map_le_of_algHom {K : Type*} [Field K] [Algebra F K] (i : E →ₐ[F] K) :
    (solvableClosure F E).map i ≤ solvableClosure F K := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨L, _, hxL⟩ := mem_solvableClosure_iff.mp hx
  exact le_solvableClosure_of_algEquiv (L.toIntermediateField.equivMap i) ⟨x, hxL, rfl⟩

/-- An `F`-isomorphism from `E` to `K` maps the solvable closure of `F` in `E` onto the solvable
closure of `F` in `K`. -/
theorem solvableClosure.map_eq_of_algEquiv {K : Type*} [Field K] [Algebra F K] (i : E ≃ₐ[F] K) :
    (solvableClosure F E).map (i : E →ₐ[F] K) = solvableClosure F K :=
  (solvableClosure.map_le_of_algHom _).antisymm fun x hx ↦
    ⟨i.symm x, solvableClosure.map_le_of_algHom (i.symm : K →ₐ[F] E) ⟨x, hx, rfl⟩,
      i.apply_symm_apply x⟩

/-! ### The solvable closure is solvably closed -/

/-- If `x` lies in a finite solvable Galois extension of a normal subfield `S` of `E/F`, then a
subgroup of `Gal(E/S)` that is a term of its derived series, and is therefore normal in
`Gal(E/F)`, fixes the normal closure of `F(x)`. -/
private theorem exists_map_derivedSeries_le_fixingSubgroup [Normal F E]
    {S : IntermediateField F E} [Normal F S] {M : FiniteGaloisIntermediateField S E}
    [Group.IsSolvable Gal(M/S)] {x : E} (hx : x ∈ M.toIntermediateField) :
    ∃ n, (Subgroup.derivedSeries S.fixingSubgroup n).map S.fixingSubgroup.subtype ≤
      (normalClosure F F⟮x⟯ E).fixingSubgroup := by
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable Gal(M/S)).solvable
  refine ⟨n, ?_⟩
  set D := (Subgroup.derivedSeries S.fixingSubgroup n).map S.fixingSubgroup.subtype
  have hD : D.Normal := inferInstance
  have hxD : x ∈ fixedField D := by
    rw [mem_fixedField_iff]
    rintro _ ⟨τ, hτ, rfl⟩
    let ψ : S.fixingSubgroup →* Gal(M/S) :=
      (AlgEquiv.restrictNormalHom M).comp (fixingSubgroupEquiv S).toMonoidHom
    have hψ : ψ τ = 1 := by
      rw [← Subgroup.mem_bot, ← hn]
      exact Subgroup.map_derivedSeries_le_derivedSeries ψ n (Subgroup.mem_map_of_mem ψ hτ)
    have hτx : (fixingSubgroupEquiv S τ).restrictNormal M = 1 := by
      simpa [ψ, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] using hψ
    simpa [hτx] using (AlgEquiv.restrictNormal_commutes (fixingSubgroupEquiv S τ) M ⟨x, hx⟩).symm
  rw [← le_fixedField_iff_le_fixingSubgroup, normalClosure_le_iff_of_normal]
  exact adjoin_simple_le_iff.mpr hxD

/-- An element of a normal extension `E/F` that lies in a finite solvable Galois extension of the
solvable closure of `F` in `E` lies in the solvable closure. -/
private theorem mem_solvableClosure_of_mem [Normal F E]
    {M : FiniteGaloisIntermediateField (solvableClosure F E) E}
    (hM : Group.IsSolvable Gal(M/solvableClosure F E)) {x : E} (hx : x ∈ M.toIntermediateField) :
    x ∈ solvableClosure F E := by
  have hxsep : IsSeparable F x :=
    .of_algebra_isSeparable_of_isSeparable (E := solvableClosure F E) F <|
      le_separableClosure (solvableClosure F E) E M.toIntermediateField hx
  set S := solvableClosure F E
  obtain ⟨n, hn⟩ := exists_map_derivedSeries_le_fixingSubgroup hx
  have : Algebra.IsSeparable F F⟮x⟯ :=
    (isSeparable_adjoin_simple_iff_isSeparable _ _).mpr hxsep
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hxsep.isIntegral
  set L := normalClosure F F⟮x⟯ E
  have : IsGalois F L := ⟨⟩
  let r : Gal(E/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  -- The image `A` of `Gal(E/S)` in `Gal(L/F)` is a solvable normal subgroup.
  let A : Subgroup Gal(L/F) := S.fixingSubgroup.map r
  have hA : A.Normal := .map inferInstance r (AlgEquiv.restrictNormalHom_surjective E)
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
  have : IsGalois F (lift T) := .of_algEquiv (liftAlgEquiv T)
  have : FiniteDimensional F (lift T) := (liftAlgEquiv T).toLinearEquiv.finiteDimensional
  -- `T` is by definition the fixed field of the image of `Gal(E/S)` in `Gal(L/F)`.
  have hT : lift T = fixedField S.fixingSubgroup ⊓ L :=
    (InfiniteGalois.restrict_fixedField S.fixingSubgroup L).symm
  have hTS : lift T ≤ S := fun y hy ↦ by
    have hysep : IsSeparable F y := le_separableClosure F E (lift T) hy
    rw [hT] at hy
    obtain ⟨z, rfl⟩ := mem_range_algebraMap_of_isSeparable_of_fixed (hysep.tower_top S) fun σ ↦
      (mem_fixedField_iff _ _).mp (mem_inf.mp hy).1 _ ((fixingSubgroupEquiv S).symm σ).property
    exact z.property
  have : Group.IsSolvable Gal(T/F) :=
    (liftAlgEquiv T).autCongr.isSolvable_congr.mpr (le_solvableClosure_iff.mp hTS)
  have : Group.IsSolvable Gal(L/F) :=
    Group.isSolvable_of_ker_le_range A.subtype (AlgEquiv.restrictNormalHom T) <| by
      rw [restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField,
        Subgroup.range_subtype]
  exact L.le_solvableClosure (le_normalClosure _ (mem_adjoin_simple_self F x))

/-- **The solvable closure of the solvable closure is trivial**, in a normal extension `E/F`: every
finite solvable Galois extension of the solvable closure of `F` in `E` that lies in `E` is trivial.
Normality is needed: for `E = ℚ(√(1 + √2))` the solvable closure of `ℚ` in `E` is `ℚ(√2)`, and
`E/ℚ(√2)` is quadratic. -/
theorem solvableClosure_solvableClosure_eq_bot [Normal F E] :
    solvableClosure (solvableClosure F E) E = ⊥ :=
  le_bot_iff.mp fun x hx ↦ by
    obtain ⟨M, hM, hxM⟩ := mem_solvableClosure_iff.mp hx
    exact mem_bot.mpr ⟨⟨x, mem_solvableClosure_of_mem hM hxM⟩, rfl⟩

/-- **The solvable closure in a solvably closed field does not depend on the field**: an embedding
of a solvably closed extension `E` of `F` into any extension `K` of `F` maps the solvable closure
of `F` in `E` onto the solvable closure of `F` in `K`. -/
theorem solvableClosure.map_eq_of_isSolvablyClosed {K : Type*} [Field K] [Algebra F K]
    [IsSolvablyClosed E] (i : E →ₐ[F] K) :
    (solvableClosure F E).map i = solvableClosure F K := by
  refine (solvableClosure.map_le_of_algHom i).antisymm fun x hx ↦ ?_
  obtain ⟨L, _, hxL⟩ := mem_solvableClosure_iff.mp hx
  -- `L` embeds in `E`, and its image `f(L)` is mapped to `L` because `L/F` is normal.
  obtain ⟨f⟩ := IsSolvablyClosed.nonempty_algHom F L E
  refine map_mono i (le_solvableClosure_of_algEquiv f.equivFieldRange) ?_
  rwa [AlgHom.map_fieldRange, AlgHom.fieldRange_of_normal]

/-- **The solvable closure in a solvably closed extension is solvably closed.** -/
instance isSolvablyClosed_solvableClosure [IsSolvablyClosed E] :
    IsSolvablyClosed (solvableClosure F E) := by
  -- Compare `E` with a separable closure `Ω` of `F`, which is normal over `F`, inside an
  -- algebraic closure of `E`.
  let Ω := SeparableClosure F
  have : IsSolvablyClosed Ω := .of_isSepClosed Ω
  let i : E →ₐ[F] AlgebraicClosure E := IsScalarTower.toAlgHom F E _
  let j : Ω →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  let e : solvableClosure F Ω ≃ₐ[F] solvableClosure F E :=
    ((solvableClosure F Ω).equivMap j).trans <|
      (equivOfEq ((solvableClosure.map_eq_of_isSolvablyClosed j).trans
        (solvableClosure.map_eq_of_isSolvablyClosed i).symm)).trans
        ((solvableClosure F E).equivMap i).symm
  suffices IsSolvablyClosed (solvableClosure F Ω) from .of_ringEquiv e.toRingEquiv
  refine ⟨fun p hp hsol ↦ ?_⟩
  have hsplits := IsSolvablyClosed.splits_codomain (f := algebraMap (solvableClosure F Ω) Ω) p hp
  obtain ⟨M, _, hroots⟩ := exists_isSolvable_rootSet_subset hp hsol hsplits
  refine hsplits.of_splits_map _ fun a ha ↦ mem_bot.mp ?_
  rw [← solvableClosure_solvableClosure_eq_bot]
  exact M.toIntermediateField.le_solvableClosure (hroots (by rwa [mem_rootSet', ← mem_aroots']))

/-- The solvable closure lies in every solvably closed intermediate field. -/
theorem solvableClosure_le {K : IntermediateField F E} [IsSolvablyClosed K] :
    solvableClosure F E ≤ K := by
  rw [solvableClosure_def]
  refine iSup_le fun ⟨L, _⟩ ↦ ?_
  obtain ⟨f⟩ := IsSolvablyClosed.nonempty_algHom F L K
  rw [← AlgHom.fieldRange_of_normal (K.val.comp f)]
  rintro _ ⟨y, rfl⟩
  exact (f y).property

/-- **The solvable closure in a solvably closed extension is the smallest solvably closed
intermediate field.** -/
theorem isLeast_solvableClosure [IsSolvablyClosed E] :
    IsLeast {K : IntermediateField F E | IsSolvablyClosed K} (solvableClosure F E) :=
  ⟨isSolvablyClosed_solvableClosure, fun K (_ : IsSolvablyClosed K) ↦ solvableClosure_le⟩

/-- A solvably closed field is its own solvable closure in every extension. -/
theorem solvableClosure_eq_bot [IsSolvablyClosed F] : solvableClosure F E = ⊥ :=
  have : IsSolvablyClosed (⊥ : IntermediateField F E) :=
    .of_ringEquiv (botEquiv F E).symm.toRingEquiv
  le_bot_iff.mp solvableClosure_le

/-- In characteristic zero, the solvable closure of a field in a solvably closed extension, for
instance in an algebraic closure, consists of the elements that are solvable by radicals. -/
theorem solvableClosure_eq_solvableByRad [CharZero F] [IsSolvablyClosed E] :
    solvableClosure F E = solvableByRad F E := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨L, _, hxL⟩ := mem_solvableClosure_iff.mp hx
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    have : NeZero (finrank F L) := ⟨finrank_pos.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (finrank F L)
    exact L.val.fieldRange_le_solvableByRad hζ dvd_rfl ⟨⟨x, hxL⟩, rfl⟩
  · have hsep : IsSeparable F x :=
      (minpoly.irreducible (isIntegral_of_mem_solvableByRad hx)).separable
    have hsol := isSolvable_gal_minpoly hx
    exact (mem_solvableClosure_iff_isSolvable_gal_minpoly hsep
      (IsSolvablyClosed.splits_codomain _ hsep)).mpr hsol

end TauCeti
