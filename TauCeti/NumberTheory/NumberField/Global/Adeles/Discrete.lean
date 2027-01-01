/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# A number field is discrete in its adele ring

Let `K` be a number field with adele ring `𝔸[K] = K∞ × 𝔸ᶠ[K]`.  The diagonal copy of `K`, which is
Mathlib's `NumberField.AdeleRing.principalSubgroup (𝓞 K) K`, is a discrete and closed additive
subgroup of `𝔸[K]`, and the quotient `𝔸[K] / K` is Hausdorff.  An explicit neighbourhood of zero
meeting `K` only in `0` is the set of adeles of norm less than `1` at every infinite place and
integral at every finite place.

Consequently a compact set of adeles contains only finitely many elements of `K`, and a compact
set of adelic vectors `ι → 𝔸[K]`, for a finite index type `ι`, contains only finitely many vectors
of `K^ι`. This is how lattice counts over a number field are shown to be finite: a condition at
the finite places that confines the finite adeles to a compact set, such as integrality with
respect to an adelic lattice, together with a bound at every infinite place, cuts out a compact
set of adeles.

The infinite component cannot be dropped: `K` is dense in the finite adele ring.  Together with the
compactness of `𝔸[K] / K`, discreteness says that `K` is a cocompact lattice in `𝔸[K]`, the
additive fact underlying the compactness of the norm-one idele class group.

## Main results

* `TauCeti.GlobalNumberFields.adeleBox`: the box of radius `r`, of adeles of norm less than `r`
  at every infinite place and integral at every finite place; it is open
  (`TauCeti.GlobalNumberFields.isOpen_adeleBox`) and closed under subtraction with added radii
  (`TauCeti.GlobalNumberFields.sub_mem_adeleBox`).
* `TauCeti.GlobalNumberFields.isCompact_closedAdeleBox`: the closed box of radius `r`, of adeles
  of norm at most `r` at every infinite place and integral at every finite place, is compact.
* `TauCeti.GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles`:
  the only element of `K` whose adele has norm less than `1` at every infinite place and is
  integral at every finite place is `0`.
* `TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup`: `K` is discrete in `𝔸[K]`;
  `TauCeti.GlobalNumberFields.exists_mem_nhds_zero_eq_zero_of_algebraMap_mem`: so some
  neighbourhood of `0` in `𝔸[K]` meets `K` only in `0`.
* `TauCeti.GlobalNumberFields.discreteTopology_range_algebraMap`: `K` is discrete in its adele ring
  with finite adeles formed over any ring of integers `R` of `K`, for instance over `ℤ` if `K = ℚ`.
* `TauCeti.GlobalNumberFields.isClosed_principalSubgroup`: `K` is closed in `𝔸[K]`.
* `TauCeti.GlobalNumberFields.t3Space_quotient_principalSubgroup`: `𝔸[K] / K` is Hausdorff.
* `TauCeti.GlobalNumberFields.finite_preimage_algebraMap_of_isCompact`: a compact set of adeles
  contains finitely many elements of `K`.
* `TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact`: a compact set of adelic
  vectors contains finitely many rational vectors.
* `TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact_prod`: only finitely many rational
  vectors have their infinite and finite adelic images in given compact sets.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing Topology NNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The *box of radius `r`* in the adeles of `K`: the adeles whose component at every infinite
place has absolute value less than `r` and whose finite part lies in the integral finite adeles
`Ô`. -/
def adeleBox (r : ℝ≥0) : Set 𝔸[K] :=
  {a | (∀ w, ‖a.1 w‖ < r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}

variable {K} in
/-- An adele lies in the box of radius `r` when its components at the infinite places have
absolute value less than `r` and its finite part is integral. -/
@[simp]
theorem mem_adeleBox {r : ℝ≥0} {a : 𝔸[K]} :
    a ∈ adeleBox K r ↔ (∀ w, ‖a.1 w‖ < r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K :=
  Iff.rfl

/-- The box of radius `r` in the adeles is open. -/
theorem isOpen_adeleBox (r : ℝ≥0) : IsOpen (adeleBox K r) := by
  simp only [adeleBox, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun w ↦ isOpen_lt
    (continuous_norm.comp ((continuous_apply w).comp continuous_fst)) continuous_const).inter
    ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage continuous_snd)

variable {K} in
/-- The difference of an element in the box of radius `r` and an element in the box of radius `s`
lies in the box of radius `r + s`. -/
theorem sub_mem_adeleBox {r s : ℝ≥0} {a b : 𝔸[K]} (ha : a ∈ adeleBox K r)
    (hb : b ∈ adeleBox K s) : a - b ∈ adeleBox K (r + s) := by
  refine mem_adeleBox.mpr ⟨fun w ↦ ?_, ?_⟩
  · rw [AdeleRing.fst_sub, Pi.sub_apply, NNReal.coe_add]
    exact (norm_sub_le _ _).trans_lt
      (add_lt_add ((mem_adeleBox.mp ha).1 w) ((mem_adeleBox.mp hb).1 w))
  · rw [AdeleRing.snd_sub]
    exact sub_mem (mem_adeleBox.mp ha).2 (mem_adeleBox.mp hb).2

/-- The *closed box of radius `r`* of adeles: absolute value at most `r` at every infinite place,
and integral at every finite place. It contains the open box `adeleBox K r`. -/
def closedAdeleBox (r : ℝ≥0) : Set 𝔸[K] :=
  {a | (∀ w, ‖a.1 w‖ ≤ r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}

variable {K} in
/-- An adele lies in the closed box of radius `r` exactly when its components at the infinite
places have absolute value at most `r` and its finite part is integral. -/
@[simp]
theorem mem_closedAdeleBox {r : ℝ≥0} {a : 𝔸[K]} :
    a ∈ closedAdeleBox K r ↔
      (∀ w, ‖a.1 w‖ ≤ r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K :=
  Iff.rfl

variable {K} in
/-- The open box of radius `r` lies in the closed box of radius `r`. -/
theorem adeleBox_subset_closedAdeleBox (r : ℝ≥0) : adeleBox K r ⊆ closedAdeleBox K r :=
  fun _ ha ↦ mem_closedAdeleBox.2 ⟨fun w ↦ ((mem_adeleBox.1 ha).1 w).le, (mem_adeleBox.1 ha).2⟩

/-- The closed box of radius `r` of adeles is compact. -/
theorem isCompact_closedAdeleBox (r : ℝ≥0) : IsCompact (closedAdeleBox K r) := by
  have hset : closedAdeleBox K r =
      ((Set.univ.pi fun w : InfinitePlace K ↦ Metric.closedBall (0 : w.Completion) r :
        Set (InfiniteAdeleRing K)) ×ˢ (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])) := by
    -- membership in the product is membership of the two components
    ext a
    rw [mem_closedAdeleBox, Set.mem_prod, Set.mem_univ_pi, SetLike.mem_coe]
    simp only [Metric.mem_closedBall, dist_zero_right]
  rw [hset]
  exact (isCompact_univ_pi_closedBall K r).prod FiniteAdeleRing.isCompact_integralAdeles

variable {K} in
/-- The only element of a number field whose adele has norm less than `1` at every infinite place
and is integral at every finite place is `0`. -/
theorem eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles {x : K}
    (hinf : ∀ w : InfinitePlace K, ‖(algebraMap K 𝔸[K] x).1 w‖ < 1)
    (hfin : (algebraMap K 𝔸[K] x).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    x = 0 := by
  obtain ⟨a, rfl⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) x).mp hfin
  have hlt (w : InfinitePlace K) : w (algebraMap (𝓞 K) K a) < 1 :=
    by
    simpa only [NumberField.AdeleRing.algebraMap_fst_apply,
      InfiniteAdeleRing.algebraMap_apply,
      NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe,
      AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_toAbs, WithAbs.equiv_apply,
      InfinitePlace.coe_apply] using hinf w
  by_contra ha
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (hlt w).not_ge <| InfinitePlace.one_le_of_lt_one (by simpa using ha) fun z _ ↦ hlt z

/-- **`K` is discrete in its adele ring**: the diagonal copy of a number field is a discrete
additive subgroup of `𝔸[K]`. -/
instance discreteTopology_principalSubgroup :
    DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert (isOpen_adeleBox K 1).preimage continuous_subtypeVal
  ext ⟨_, x, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, mem_adeleBox, NNReal.coe_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : x = 0 := (AdeleRing.algebraMap_injective (𝓞 K) K).eq_iff.mp <| by
      simpa using congrArg Subtype.val h
    exact ⟨fun w ↦ by
      -- The diagonal adele's coordinate is definitionally this field algebra map;
      -- expose that coordinate so simplification can use `map_zero` and `norm_zero`.
      change ‖(algebraMap K w.Completion) 0‖ < 1
      simp,
      (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) 0).mpr ⟨0, map_zero _⟩⟩
  · obtain rfl := eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles h.1 h.2
    simp

variable {K} in
/-- **A number field `K` is discrete in its adele ring**, with finite adeles formed over any ring of
integers `R` of `K`, for instance over `ℤ` if `K = ℚ`. -/
instance discreteTopology_range_algebraMap {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K] :
    DiscreteTopology (Set.range (algebraMap K (AdeleRing R K))) := by
  -- Compare with the adele ring over `𝓞 K` along the isomorphism `R ≃ 𝓞 K`.
  let e : R ≃+* 𝓞 K := (IsIntegralClosure.equiv ℤ R K (𝓞 K)).toRingEquiv
  let _ : Algebra R (𝓞 K) := e.toRingHom.toAlgebra
  have : IsScalarTower R (𝓞 K) K :=
    .of_algebraMap_eq fun x ↦ (IsIntegralClosure.algebraMap_equiv ℤ R K (𝓞 K) x).symm
  have : Algebra.IsIntegral R (𝓞 K) := Algebra.isIntegral_of_surjective e.surjective
  have hmem (x : Set.range (algebraMap K (AdeleRing R K))) :
      adeleExtension R K (𝓞 K) K x ∈ AdeleRing.principalSubgroup (𝓞 K) K := by
    obtain ⟨_, q, rfl⟩ := x
    exact ⟨q, (adeleExtension_algebraMap R K (𝓞 K) K q).symm⟩
  refine .of_continuous_injective (f := fun x ↦ (⟨_, hmem x⟩ : AdeleRing.principalSubgroup (𝓞 K) K))
    (((continuous_adeleExtension R K (𝓞 K) K).comp continuous_subtypeVal).subtype_mk _) ?_
  rintro ⟨_, q, rfl⟩ ⟨_, r, rfl⟩ h
  have h' := congrArg Subtype.val h
  simp only [adeleExtension_algebraMap, Algebra.algebraMap_self, RingHom.id_apply] at h'
  obtain rfl := AdeleRing.algebraMap_injective (𝓞 K) K h'
  rfl

/-- **A neighbourhood of `0` in the adeles meeting `K` only in `0`**: the diagonal copy of a
number field is discrete in `𝔸[K]`, so some neighbourhood of `0` in `𝔸[K]` contains the image of
no nonzero element of `K`. -/
theorem exists_mem_nhds_zero_eq_zero_of_algebraMap_mem :
    ∃ N ∈ 𝓝 (0 : 𝔸[K]), ∀ x : K, algebraMap K 𝔸[K] x ∈ N → x = 0 := by
  have h0 : ({0} : Set (AdeleRing.principalSubgroup (𝓞 K) K)) ∈ 𝓝 0 := mem_nhds_discrete.2 rfl
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at h0
  obtain ⟨N, hN, hN0⟩ := h0
  refine ⟨N, hN, fun x hx ↦ AdeleRing.algebraMap_injective (𝓞 K) K ?_⟩
  have : (⟨algebraMap K 𝔸[K] x, x, rfl⟩ : AdeleRing.principalSubgroup (𝓞 K) K) = 0 := hN0 hx
  simpa using congrArg Subtype.val this

/-- **`K` is closed in its adele ring**: the diagonal copy of a number field is a closed additive
subgroup of `𝔸[K]`. -/
theorem isClosed_principalSubgroup :
    IsClosed (AdeleRing.principalSubgroup (𝓞 K) K : Set 𝔸[K]) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- The quotient `𝔸[K] / K` of the adele ring of a number field by its diagonal copy of `K` is
Hausdorff, and indeed regular. -/
instance t3Space_quotient_principalSubgroup :
    T3Space (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
  haveI := isClosed_principalSubgroup K
  inferInstance

variable {K}

/-- **A compact set of adeles contains finitely many elements of the number field**, as the
diagonal copy of `K` is a discrete subgroup of `𝔸[K]`. -/
theorem finite_preimage_algebraMap_of_isCompact {s : Set 𝔸[K]} (hs : IsCompact s) :
    (algebraMap K 𝔸[K] ⁻¹' s).Finite := by
  -- `x ↦ algebraMap x` is an injection `f` of `K` into the principal subgroup, whose points in
  -- `s` form a finite set; the preimage of that set under `f` is `algebraMap ⁻¹' s` by definition
  -- of `f`.
  let f : K → AdeleRing.principalSubgroup (𝓞 K) K := fun x ↦ ⟨algebraMap K 𝔸[K] x, x, rfl⟩
  have hf : Function.Injective f := fun x y h ↦
    AdeleRing.algebraMap_injective (𝓞 K) K (congrArg Subtype.val h)
  exact ((AdeleRing.principalSubgroup (𝓞 K) K).finite_preimage_coe_of_isCompact hs).preimage
    (f := f) hf.injOn

/-- **A compact set of adelic vectors contains finitely many rational vectors**: for a finite
index type `ι`, only finitely many `x : ι → K` have their diagonal image in a compact set
`s ⊆ ι → 𝔸[K]`. -/
theorem finite_setOf_comp_mem_of_isCompact {ι : Type*} [Finite ι] {s : Set (ι → 𝔸[K])}
    (hs : IsCompact s) : {x : ι → K | algebraMap K 𝔸[K] ∘ x ∈ s}.Finite := by
  refine (Set.Finite.pi' fun i ↦ finite_preimage_algebraMap_of_isCompact
    (hs.image (continuous_apply i))).subset fun x hx i ↦ ?_
  exact ⟨_, hx, rfl⟩

/-- Only finitely many rational vectors have their infinite and finite adelic images in given
compact sets. -/
theorem finite_setOf_comp_mem_of_isCompact_prod {ι : Type*} [Finite ι]
    {B : Set (ι → InfiniteAdeleRing K)} {C : Set (ι → 𝔸ᶠ[K])}
    (hB : IsCompact B) (hC : IsCompact C) :
    {x : ι → K | algebraMap K (InfiniteAdeleRing K) ∘ x ∈ B ∧
      algebraMap K 𝔸ᶠ[K] ∘ x ∈ C}.Finite := by
  refine (finite_setOf_comp_mem_of_isCompact
    ((hB.prod hC).image (adelicVectorEquiv (𝓞 K) K ι).continuous)).subset fun x hx ↦
      ⟨(_, _), hx, funext fun i ↦ (adelicVectorEquiv_apply _ i).trans ?_⟩
  exact Prod.ext (AdeleRing.algebraMap_fst_def (𝓞 K) K _).symm
    (AdeleRing.algebraMap_snd_def (𝓞 K) K _).symm

end TauCeti.GlobalNumberFields
