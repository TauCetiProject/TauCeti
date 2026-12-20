/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

/-!
# The norm map of ideles and idele classes

Let `L / K` be an extension of number fields. The norm map of adeles `adeleNorm` is
multiplicative and continuous, so it restricts to a continuous homomorphism of idele groups

`ideleNormMap K L : 𝕀_L →ₜ* 𝕀_K`.

Its coordinate at a place `v` of `K` is the product, over the places `w ∣ v` of `L`, of the local
norms `N_{L_w/K_v}` of the coordinates at `w`. It sends the principal idele of `x ∈ Lˣ` to the
principal idele of `N_{L/K}(x)`, so it descends to a continuous homomorphism of idele class groups

`ideleClassNormMap K L : C_L →ₜ* C_K`.

Composed with extension of ideles from `K` to `L`, both maps are the `[L : K]`-th power map.

This is the norm in the direction `L → K`, opposite to the extension maps `ideleExtension` and
`ideleClassExtension`. It is not to be confused with the absolute idele norm `ideleNorm`, a
homomorphism to `ℝ≥0ˣ`.

## Main definitions

* `TauCeti.GlobalNumberFields.normOneIdeles`: the subgroup of ideles with relative norm one.
* `TauCeti.GlobalNumberFields.ideleNormMap`: the norm map `𝕀_L →ₜ* 𝕀_K` of idele groups.
* `TauCeti.GlobalNumberFields.ideleClassNormMap`: the induced norm map `C_L →ₜ* C_K` of idele
  class groups.

## Main results

* `TauCeti.GlobalNumberFields.continuous_ideleNormMap`,
  `TauCeti.GlobalNumberFields.continuous_ideleClassNormMap`: the relative norm maps are continuous.
* `TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleNormMap`,
  `TauCeti.GlobalNumberFields.ideleInfiniteCoord_ideleNormMap`: the coordinate of the norm of an
  idele at a place `v` of `K` is the product of the local norms of its coordinates at the places
  above `v`.
* `TauCeti.GlobalNumberFields.ideleNormMap_ofCompletion`,
  `TauCeti.GlobalNumberFields.ideleClassNormMap_ofCompletion`: the norm of an idele, or of an
  idele class, concentrated at one infinite place `w` is concentrated at the place below `w`,
  with the local norm as coordinate.
* `TauCeti.GlobalNumberFields.ideleNormMap_ofAdicCompletion`,
  `TauCeti.GlobalNumberFields.ideleClassNormMap_ofAdicCompletion`: the same at a finite place.
* `TauCeti.GlobalNumberFields.ideleNormMap_unitEmbedding`: the norm of a principal idele is the
  principal idele of the global norm.
* `NumberField.IdeleGroup.toFiniteIdele_ideleNormMap`, `Units.ideleNormMap_ofFiniteIdele`: the
  idele norm acts on finite components by the finite adele norm.
* `TauCeti.GlobalNumberFields.toFiniteIdele_ideleNormMap_mem_integralUnits`: the norm of an idele
  with finite part in `Ô_L^×` has finite part in `Ô_K^×`.
* `TauCeti.GlobalNumberFields.ideleNormMap_ideleExtension`,
  `TauCeti.GlobalNumberFields.ideleClassNormMap_ideleClassExtension`: the norm of an idele, or of
  an idele class, extended from `K` is its `[L : K]`-th power.
* `TauCeti.GlobalNumberFields.ideleNormMap_comp`,
  `TauCeti.GlobalNumberFields.ideleClassNormMap_comp`: norm maps compose in towers.
* `TauCeti.GlobalNumberFields.range_ideleClassNormMap_le_of_algHom`: a larger extension has a
  smaller idele-class norm group.
* `TauCeti.GlobalNumberFields.range_ideleClassNormMap_eq_of_algEquiv`: `K`-isomorphic extensions
  have the same idele-class norm group.
* `TauCeti.GlobalNumberFields.range_ideleClassNormMap`,
  `TauCeti.GlobalNumberFields.index_range_ideleClassNormMap`: the idele-class norm group
  `N_{L/K}(C_L)` is the image of `N_{L/K}(𝕀_L)` in `C_K`, so its index in `C_K` is the index of
  `Kˣ · N_{L/K}(𝕀_L)` in `𝕀_K`.
* `TauCeti.GlobalNumberFields.isClosed_normOneIdeles`,
  `TauCeti.GlobalNumberFields.instLocallyCompactSpaceNormOneIdeles`: the norm-one ideles form a
  closed, hence locally compact, subgroup.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter VI, §2.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The norm map of ideles** `N_{L/K} : 𝕀_L →ₜ* 𝕀_K`, the restriction of the multiplicative
norm map of adeles `adeleNorm` to units. -/
def ideleNormMap : IdeleGroup (𝓞 L) L →ₜ* IdeleGroup (𝓞 K) K where
  toMonoidHom := Units.map (adeleNorm K L)
  continuous_toFun := (continuous_adeleNorm K L).units_map _

variable {K L} in
/-- The underlying adele of the norm of an idele is the adele norm of its underlying adele. -/
@[simp]
theorem coe_ideleNormMap (x : IdeleGroup (𝓞 L) L) :
    (ideleNormMap K L x : AdeleRing (𝓞 K) K) = adeleNorm K L x :=
  (rfl)

/-- The relative idele norm is continuous for the units topology, which controls both an
adele and its inverse. -/
@[continuity, fun_prop]
theorem continuous_ideleNormMap : Continuous (ideleNormMap K L) :=
  (ideleNormMap K L).continuous

variable {K L} in
/-- **The finite coordinates of the idele norm.** The coordinate of `N_{L/K}(x)` at a finite place
`v` of `K` is the product over the places `w ∣ v` of `N_{L_w/K_v}(x_w)`. -/
@[simp]
theorem ideleFiniteCoord_ideleNormMap (v : HeightOneSpectrum (𝓞 K)) (x : IdeleGroup (𝓞 L) L) :
    v.ideleFiniteCoord (ideleNormMap K L x) =
      ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        Algebra.normUnits (v.adicCompletion K) (w.val.ideleFiniteCoord x) := by
  apply Units.ext
  rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_finprod _ (Set.toFinite _)]
  simp

variable {K L} in
/-- **The infinite coordinates of the idele norm.** The coordinate of `N_{L/K}(x)` at an infinite
place `v` of `K` is the product over the places `w ∣ v` of `N_{L_w/K_v}(x_w)`. -/
@[simp]
theorem ideleInfiniteCoord_ideleNormMap (v : InfinitePlace K) (x : IdeleGroup (𝓞 L) L) :
    v.ideleInfiniteCoord (ideleNormMap K L x) =
      ∏ᶠ w : {w : InfinitePlace L // w.LiesOver v},
        Algebra.normUnits v.Completion (w.val.ideleInfiniteCoord x) := by
  apply Units.ext
  rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_finprod _ (Set.toFinite _)]
  simp

variable {K L} in
/-- **The norm of an idele concentrated at one infinite place.** If `w` lies over `v`, the norm
of the idele that is `u` at `w` and `1` elsewhere is the idele that is `N_{L_w/K_v}(u)` at `v`
and `1` elsewhere. -/
theorem ideleNormMap_ofCompletion (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (u : w.Completionˣ) :
    ideleNormMap K L (IdeleGroup.ofCompletion (𝓞 L) L w u) =
      IdeleGroup.ofCompletion (𝓞 K) K v (Algebra.normUnits v.Completion u) := by
  refine IdeleGroup.ext (fun v' ↦ ?_) (fun v' ↦ ?_)
  · rw [ideleInfiniteCoord_ideleNormMap]
    by_cases hv : v' = v
    · subst hv
      rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_self, finprod_eq_single _ ⟨w, ‹_›⟩]
      · rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_self]
      · rintro ⟨w', hw'⟩ hne
        rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w' fun h ↦ hne (Subtype.ext h),
          map_one]
    · -- No place above `v'` is `w`, so every factor is trivial.
      rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne v' hv]
      refine finprod_eq_one_of_forall_eq_one fun w' ↦ ?_
      have hne : w'.val ≠ w := by
        rintro h
        apply hv
        rw [← LiesOver.comap_eq w'.val v', ← LiesOver.comap_eq w v, h]
      rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w'.val hne, map_one]
  · simp only [ideleFiniteCoord_ideleNormMap,
      HeightOneSpectrum.ideleFiniteCoord_ofCompletion, map_one, finprod_one]

variable {K L} in
/-- **The norm of an idele concentrated at one finite place.** If `w` lies over `v`, the norm of
the idele that is `u` at `w` and `1` elsewhere is the idele that is `N_{L_w/K_v}(u)` at `v` and
`1` elsewhere. -/
theorem ideleNormMap_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (u : (w.adicCompletion L)ˣ) :
    ideleNormMap K L (IdeleGroup.ofAdicCompletion (𝓞 L) L w u) =
      IdeleGroup.ofAdicCompletion (𝓞 K) K v (Algebra.normUnits (v.adicCompletion K) u) := by
  refine IdeleGroup.ext (fun v' ↦ ?_) (fun v' ↦ ?_)
  · simp only [ideleInfiniteCoord_ideleNormMap,
      InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, map_one, finprod_one]
  · rw [ideleFiniteCoord_ideleNormMap]
    by_cases hv : v' = v
    · subst hv
      rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, finprod_eq_single _ ⟨w, ‹_›⟩]
      · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      · rintro ⟨w', hw'⟩ hne
        rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w'
          fun h ↦ hne (Subtype.ext h), map_one]
    · -- No place above `v'` is `w`, so every factor is trivial.
      rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hv]
      refine finprod_eq_one_of_forall_eq_one fun w' ↦ ?_
      have hne : w'.val ≠ w := by
        rintro rfl
        exact hv (HeightOneSpectrum.ext
          (w'.property.over.trans ‹w'.val.asIdeal.LiesOver v.asIdeal›.over.symm))
      rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w'.val hne, map_one]

/-- The norm of a principal idele is the principal idele of the norm of `L / K`. -/
@[simp]
theorem ideleNormMap_unitEmbedding (x : Lˣ) :
    ideleNormMap K L (IdeleGroup.unitEmbedding (𝓞 L) L x) =
      IdeleGroup.unitEmbedding (𝓞 K) K (Algebra.normUnits K x) := by
  apply Units.ext
  simp

variable {K L} in
/-- The finite component of the norm of an idele is the finite adele norm of its finite
component. -/
@[simp]
theorem _root_.NumberField.IdeleGroup.toFiniteIdele_ideleNormMap (x : IdeleGroup (𝓞 L) L) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (ideleNormMap K L x) =
      Units.map (finiteAdeleNorm K L) (IdeleGroup.toFiniteIdele (𝓞 L) L x) := by
  apply Units.ext
  simp

variable {K L} in
/-- The norm of an idele with trivial infinite components is the idele, with trivial infinite
components, of the finite adele norm. -/
@[simp]
theorem _root_.Units.ideleNormMap_ofFiniteIdele (a : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    ideleNormMap K L (IdeleGroup.ofFiniteIdele (𝓞 L) L a) =
      IdeleGroup.ofFiniteIdele (𝓞 K) K (Units.map (finiteAdeleNorm K L) a) := by
  apply Units.ext
  -- The infinite component of the norm is the norm of `1`.
  refine Prod.ext ?_ ?_ <;> simp

variable {K L} in
/-- The norm of an idele whose finite part is a unit of `Ô_L` has finite part a unit of `Ô_K`:
the local norms carry `𝒪_w` into `𝒪_v`, and the norm of the inverse is the inverse of the norm. -/
theorem toFiniteIdele_ideleNormMap_mem_integralUnits {x : IdeleGroup (𝓞 L) L}
    (hx : IdeleGroup.toFiniteIdele (𝓞 L) L x ∈ FiniteAdeleRing.integralUnits (𝓞 L) L) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (ideleNormMap K L x) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
  rw [FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem] at hx ⊢
  rw [IdeleGroup.toFiniteIdele_ideleNormMap, ← map_inv, Units.coe_map, Units.coe_map]
  exact ⟨finiteAdeleNorm_mem_integralAdeles hx.1, finiteAdeleNorm_mem_integralAdeles hx.2⟩

/-- The norm of an idele extended from `K` is its `[L : K]`-th power. -/
@[simp]
theorem ideleNormMap_ideleExtension (x : IdeleGroup (𝓞 K) K) :
    ideleNormMap K L (ideleExtension K L x) = x ^ Module.finrank K L := by
  apply Units.ext
  simp

/-- Norm maps of ideles compose in a tower of number fields. -/
@[simp]
theorem ideleNormMap_comp (M : Type*) [Field M] [NumberField M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] :
    (ideleNormMap K L).comp (ideleNormMap L M) = ideleNormMap K M := by
  apply ContinuousMonoidHom.ext
  intro x
  apply Units.ext
  simpa only [ContinuousMonoidHom.coe_comp, Function.comp_apply, MonoidHom.comp_apply,
    coe_ideleNormMap] using
    DFunLike.congr_fun (adeleNorm_comp K L M) (x : AdeleRing (𝓞 M) M)

/-- The norm map of ideles sends principal ideles to principal ideles. -/
theorem principalSubgroup_le_comap_ideleNormMap :
    IdeleGroup.principalSubgroup (𝓞 L) L ≤
      (IdeleGroup.principalSubgroup (𝓞 K) K).comap (ideleNormMap K L).toMonoidHom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Algebra.normUnits K x, (ideleNormMap_unitEmbedding K L x).symm⟩

/-- **The norm map of idele classes** `N_{L/K} : C_L →ₜ* C_K`, induced by the norm map of
ideles. -/
def ideleClassNormMap : IdeleClassGroup (𝓞 L) L →ₜ* IdeleClassGroup (𝓞 K) K :=
  ContinuousMonoidHom.quotientLift
    ((QuotientTopGroup.mk (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (ideleNormMap K L)) (IdeleGroup.principalSubgroup (𝓞 L) L) (by
        intro x hx
        simpa using principalSubgroup_le_comap_ideleNormMap K L hx)

variable {K L} in
/-- On an idele class, the norm is represented by the norm of a representing idele. -/
@[simp]
theorem ideleClassNormMap_mk (x : IdeleGroup (𝓞 L) L) :
    ideleClassNormMap K L (x : IdeleClassGroup (𝓞 L) L) =
      (ideleNormMap K L x : IdeleClassGroup (𝓞 K) K) := by
  rw [ideleClassNormMap, ContinuousMonoidHom.quotientLift_mk]
  rw [ContinuousMonoidHom.comp_toFun, QuotientTopGroup.mk_apply]

variable {K L} in
/-- **The idele-class norm group is the image of the idele norm group**: `N_{L/K}(C_L)` is the
image of `N_{L/K}(𝕀_L)` under the quotient map `𝕀_K → C_K`. -/
theorem range_ideleClassNormMap :
    (ideleClassNormMap K L).range =
      (ideleNormMap K L).range.map (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with
    | H x => exact ⟨_, ⟨x, rfl⟩, (ideleClassNormMap_mk x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, ideleClassNormMap_mk x⟩

variable {K L} in
/-- **The index of the idele-class norm group**: the index of `N_{L/K}(C_L)` in `C_K` is the index
of `Kˣ · N_{L/K}(𝕀_L)`, the subgroup generated by the principal ideles and the idele norms, in
`𝕀_K`. -/
theorem index_range_ideleClassNormMap :
    (ideleClassNormMap K L).range.index =
      (IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (ideleNormMap K L).range).index := by
  rw [range_ideleClassNormMap, Subgroup.index_map_mk'_eq_index_sup, sup_comm]

variable {K L} in
/-- **The norm of an idele class concentrated at one infinite place.** If `w` lies over `v`, the
norm of the class of the idele that is `u` at `w` is the class of the idele that is
`N_{L_w/K_v}(u)` at `v`. -/
theorem ideleClassNormMap_ofCompletion (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] (u : w.Completionˣ) :
    ideleClassNormMap K L (IdeleClassGroup.ofCompletion (𝓞 L) L w u) =
      IdeleClassGroup.ofCompletion (𝓞 K) K v (Algebra.normUnits v.Completion u) := by
  rw [IdeleClassGroup.ofCompletion_apply, ideleClassNormMap_mk, ideleNormMap_ofCompletion v w,
    ← IdeleClassGroup.ofCompletion_apply]

variable {K L} in
/-- **The norm of an idele class concentrated at one finite place.** If `w` lies over `v`, the
norm of the class of the idele that is `u` at `w` is the class of the idele that is
`N_{L_w/K_v}(u)` at `v`. -/
theorem ideleClassNormMap_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (u : (w.adicCompletion L)ˣ) :
    ideleClassNormMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w u) =
      IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (Algebra.normUnits (v.adicCompletion K) u) := by
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNormMap_mk,
    ideleNormMap_ofAdicCompletion v w, ← IdeleClassGroup.ofAdicCompletion_apply]

/-- The idele-class norm group `N_{L/K}(C_L)` is normal in `C_K`, which is commutative, so the
norm quotient `C_K / N_{L/K}(C_L)` is a group. -/
instance normal_range_ideleClassNormMap :
    (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range.Normal :=
  Subgroup.normal_of_isMulCommutative _

/-- The relative norm on idele classes is continuous for the quotient topology. -/
@[continuity, fun_prop]
theorem continuous_ideleClassNormMap : Continuous (ideleClassNormMap K L) :=
  (ideleClassNormMap K L).continuous

/-- The norm of an idele class extended from `K` is its `[L : K]`-th power. -/
@[simp]
theorem ideleClassNormMap_ideleClassExtension (x : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormMap K L (ideleClassExtension K L x) = x ^ Module.finrank K L := by
  induction x using QuotientGroup.induction_on with
  | H x => simp [← QuotientGroup.mk_pow]

/-- Norm maps of idele classes compose in a tower of number fields. -/
@[simp]
theorem ideleClassNormMap_comp (M : Type*) [Field M] [NumberField M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] :
    (ideleClassNormMap K L).comp (ideleClassNormMap L M) = ideleClassNormMap K M := by
  apply ContinuousMonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | H x =>
    simpa only [ContinuousMonoidHom.coe_comp, Function.comp_apply, ideleClassNormMap_mk] using
      congrArg (fun y : IdeleGroup (𝓞 K) K ↦ (y : IdeleClassGroup (𝓞 K) K))
        (DFunLike.congr_fun (ideleNormMap_comp K L M) x)

variable {K L} in
/-- **A larger extension has a smaller idele-class norm group**: if `f : L →ₐ[K] M`, then
`N_{M/K}(C_M) ≤ N_{L/K}(C_L)`. Through `f`, `M` is an extension of `L`, and
`N_{M/K} = N_{L/K} ∘ N_{M/L}`. -/
theorem range_ideleClassNormMap_le_of_algHom {M : Type*} [Field M] [NumberField M]
    [Algebra K M] (f : L →ₐ[K] M) :
    (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range ≤
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  rintro _ ⟨y, rfl⟩
  exact ⟨ideleClassNormMap L M y, DFunLike.congr_fun (ideleClassNormMap_comp K L M) y⟩

variable {K L} in
/-- **`K`-isomorphic extensions have the same idele-class norm group**: if `e : L ≃ₐ[K] M`, then
`N_{L/K}(C_L) = N_{M/K}(C_M)`. -/
theorem range_ideleClassNormMap_eq_of_algEquiv {M : Type*} [Field M] [NumberField M]
    [Algebra K M] (e : L ≃ₐ[K] M) :
    (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
      (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range :=
  le_antisymm (range_ideleClassNormMap_le_of_algHom e.symm.toAlgHom)
    (range_ideleClassNormMap_le_of_algHom e.toAlgHom)

/-- The subgroup of ideles whose relative norm to the base field is one. -/
noncomputable abbrev normOneIdeles (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Subgroup (IdeleGroup (𝓞 L) L) :=
  (ideleNormMap K L).toMonoidHom.ker

/-- Membership in the relative norm-one subgroup is the norm-one equation. -/
theorem mem_normOneIdeles_iff {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {x : IdeleGroup (𝓞 L) L} :
    x ∈ normOneIdeles K L ↔ ideleNormMap K L x = 1 := (Iff.rfl)

/-- The relative norm-one ideles form a closed subgroup of the ideles. -/
theorem isClosed_normOneIdeles : IsClosed (normOneIdeles K L : Set (IdeleGroup (𝓞 L) L)) :=
  isClosed_singleton.preimage (ideleNormMap K L).continuous

/-- The relative norm-one ideles are locally compact, as a closed subgroup of the ideles. -/
instance instLocallyCompactSpaceNormOneIdeles : LocallyCompactSpace (normOneIdeles K L) :=
  (isClosed_normOneIdeles K L).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The relative norm-one ideles are the kernel of the idele norm map. -/
theorem normOneIdeles_eq_ker :
    normOneIdeles K L = (ideleNormMap K L : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 K) K).ker :=
  Subgroup.ext fun _ ↦ mem_normOneIdeles_iff.trans MonoidHom.mem_ker.symm

/-- The relative norm-one ideles are isomorphic, as topological groups, to the kernel of the idele
norm map (`normOneIdeles_eq_ker`): the identity on underlying ideles. -/
def normOneIdelesEquivKer :
    normOneIdeles K L ≃ₜ* (ideleNormMap K L : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 K) K).ker :=
  .mk' (.setCongr (congrArg SetLike.coe (normOneIdeles_eq_ker K L))) fun _ _ ↦ Subtype.ext rfl

variable {K L}

/-- `normOneIdelesEquivKer` does not change the underlying idele. -/
@[simp]
theorem coe_normOneIdelesEquivKer_apply (x : normOneIdeles K L) :
    (normOneIdelesEquivKer K L x : IdeleGroup (𝓞 L) L) = x :=
  (rfl)

/-- The inverse of `normOneIdelesEquivKer` does not change the underlying idele. -/
@[simp]
theorem coe_normOneIdelesEquivKer_symm_apply
    (x : (ideleNormMap K L : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 K) K).ker) :
    ((normOneIdelesEquivKer K L).symm x : IdeleGroup (𝓞 L) L) = x :=
  (rfl)

end TauCeti.GlobalNumberFields
