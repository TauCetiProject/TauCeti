/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent.Basic
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The absolute global Artin map

For a number field `K`, `absoluteGlobalArtinMap` maps the idele class group `C_K` to the
topological abelianization of the absolute Galois group. It specializes
`ClassFormation.absoluteArtinMap` to the global class formation. Its finite restrictions
recover `globalArtinMap` and, for abelian extensions, `ideleClassArtinMap`.
The finite abelian layers separate the points of `G_K^ab`
(`eq_of_forall_decompositionRestrict_eq`), so the finite restriction equation
`decompositionRestrict_comp_absoluteGlobalArtinMap`
(with kernel the idele-class norm group, `decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff`)
characterizes the map by `eq_absoluteGlobalArtinMap_of_forall_decompositionRestrict`.
For a single class, `absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict` recognizes
a representative coming from the absolute Galois group of an auxiliary extension field.
`OpenSubgroup.exists_absoluteGlobalArtinMap_mem_iff` identifies open subgroup preimages with
global norm subgroups using `ClassFormation.exists_absoluteArtinMap_mem_iff`. Its kernel corollary
`OpenNormalSubgroup.exists_ker_mk'_comp_absoluteGlobalArtinMap_eq` and
`isOpen_globalNormSubgroup` give `continuous_absoluteGlobalArtinMap`, and
`ClassFormation.denseRange_absoluteArtinMap` gives `denseRange_absoluteGlobalArtinMap`. By
continuity, `absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent` shows that the map kills the
identity component of `C_K`. In particular it kills the ideles concentrated at an infinite place
that are positive if the place is real (`absoluteGlobalArtinMap_ofCompletion_eq_one`), so at a real
place a negative idele has the symbol of `-1`
(`absoluteGlobalArtinMap_ofCompletion_eq_ofCompletion_neg_one`), which has order dividing two
(`absoluteGlobalArtinMap_ofCompletion_neg_one_sq`).

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4.
-/

public noncomputable section

open NumberField

namespace TauCeti.ClassFieldTheory

/-- The absolute global Artin map `C_K → G_K^ab` of a number field, obtained from the inverse
limit of finite Artin maps in the global class formation. The simplification rules act on
finite restriction and on transport to the separable-closure model, leaving the bare
symbol intact. -/
def absoluteGlobalArtinMap (K : Type) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K →* Field.absoluteGaloisGroupAbelianization K :=
  (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr.toMonoidHom.comp
    (MonoidHom.toAdditive.symm
      ((globalClassFormation K).absoluteArtinMap.comp (globalGroundEquiv K).toAddMonoidHom))

/-- The absolute global Artin symbol is the symbol of the global class formation, transported
from the separable closure to Mathlib's algebraic closure. This is not `@[simp]`:
unfolding the bare symbol would prevent rules for the restricted symbol from matching. -/
theorem absoluteGlobalArtinMap_apply (K : Type) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    absoluteGlobalArtinMap K c =
      (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
        ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul := by
  rw [absoluteGlobalArtinMap, MonoidHom.comp_apply, MonoidHom.toAdditive_symm_apply_apply]
  simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, ContinuousMulEquiv.coe_toMulEquiv]

/-- On the separable-closure model of `G_K^ab`, the absolute global Artin symbol is the
symbol of the global class formation. -/
@[simp↓]
theorem topologicalAbelianizationCongr_absoluteGlobalArtinMap (K : Type) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    (absoluteGaloisGroupRestrictEquiv K).topologicalAbelianizationCongr
        (absoluteGlobalArtinMap K c) =
      ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul := by
  rw [absoluteGlobalArtinMap_apply, ← ContinuousMulEquiv.topologicalAbelianizationCongr_symm,
    ContinuousMulEquiv.apply_symm_apply]

/-- The preimage of any open subgroup of `G_K^ab` is the norm subgroup of a finite abelian
layer, obtained by global norm limitation. This is not `@[simp]`: it chooses a layer,
rather than rewriting a membership test. -/
theorem _root_.OpenSubgroup.exists_absoluteGlobalArtinMap_mem_iff {K : Type}
    [Field K] [NumberField K] (U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup K), V.IsAbelianClassFieldLayer ∧
      ∀ c : IdeleClassGroup (𝓞 K) K, absoluteGlobalArtinMap K c ∈ U ↔
        c ∈ globalNormSubgroup K V := by
  let e := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  obtain ⟨V, hV⟩ := (globalClassFormation K).exists_absoluteArtinMap_mem_iff
    (U.comap (↑e) (map_continuous e))
  refine ⟨V.maximalAbelianLayer, V.isAbelianClassFieldLayer_maximalAbelianLayer, fun c ↦ ?_⟩
  rw [globalNormSubgroup_maximalAbelianLayer]
  refine Iff.trans ?_ ((hV (globalGroundEquiv K (.ofMul c))).trans mem_globalNormSubgroup_iff.symm)
  rw [OpenSubgroup.mem_comap, MonoidHom.coe_ofClass, absoluteGlobalArtinMap_apply]

/-- The kernel of the absolute global Artin map modulo an open normal subgroup of `G_K^ab`
is the norm subgroup of a finite abelian layer. -/
theorem _root_.OpenNormalSubgroup.exists_ker_mk'_comp_absoluteGlobalArtinMap_eq {K : Type}
    [Field K] [NumberField K] (U : OpenNormalSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup K), V.IsAbelianClassFieldLayer ∧
      ((QuotientGroup.mk' U.toSubgroup).comp (absoluteGlobalArtinMap K)).ker =
        globalNormSubgroup K V := by
  obtain ⟨V, hab, hV⟩ := U.toOpenSubgroup.exists_absoluteGlobalArtinMap_mem_iff
  refine ⟨V, hab, Subgroup.ext fun c ↦ ?_⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hV c

variable (K : Type) [Field K] [NumberField K]

/-- The absolute global Artin map of a number field is continuous. -/
theorem continuous_absoluteGlobalArtinMap : Continuous (absoluteGlobalArtinMap K) := by
  refine continuous_iff_forall_continuous_mk.mpr fun U ↦ ?_
  obtain ⟨V, _, hV⟩ := U.exists_ker_mk'_comp_absoluteGlobalArtinMap_eq
  let f := (QuotientGroup.mk' U.toSubgroup).comp (absoluteGlobalArtinMap K)
  have hopen : IsOpen (f.ker : Set (IdeleClassGroup (𝓞 K) K)) :=
    hV ▸ isOpen_globalNormSubgroup K V
  simpa only [f, MonoidHom.coe_comp, Function.comp_def, QuotientGroup.mk'_apply] using
    f.continuous_of_isOpen_ker hopen

/-- The absolute global Artin map of a number field has dense image in `G_K^ab`. -/
theorem denseRange_absoluteGlobalArtinMap : DenseRange (absoluteGlobalArtinMap K) := by
  let A := (globalClassFormation K).absoluteArtinMap
  let g : IdeleClassGroup (𝓞 K) K → _ := fun c ↦ globalGroundEquiv K (.ofMul c)
  let φ := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  have hfun : (absoluteGlobalArtinMap K : IdeleClassGroup (𝓞 K) K → _) =
      φ ∘ Additive.toMul ∘ A ∘ g :=
    funext (absoluteGlobalArtinMap_apply K)
  have hg : Function.Surjective g :=
    (globalGroundEquiv K).surjective.comp Additive.ofMul.surjective
  have hAg : DenseRange (A ∘ g) := by
    rw [DenseRange, hg.range_comp]
    exact (globalClassFormation K).denseRange_absoluteArtinMap
  rw [hfun]
  exact φ.surjective.denseRange.comp
    (Additive.toMul.surjective.denseRange.comp hAg continuous_toMul) φ.continuous

/-- The absolute global Artin map kills the connected component of the identity of `C_K`. -/
theorem absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent {c : IdeleClassGroup (𝓞 K) K}
    (hc : c ∈ connectedComponent (1 : IdeleClassGroup (𝓞 K) K)) :
    absoluteGlobalArtinMap K c = 1 := by
  have hmem : absoluteGlobalArtinMap K c ∈
      absoluteGlobalArtinMap K '' connectedComponent (1 : IdeleClassGroup (𝓞 K) K) :=
    Set.mem_image_of_mem _ hc
  rwa [(continuous_absoluteGlobalArtinMap K).image_connectedComponent_eq_singleton,
    Set.mem_singleton_iff, map_one] at hmem

section InfinitePlace

open NumberField.InfinitePlace

variable {K}

/-- The absolute global Artin map kills the class of an idele concentrated at an infinite place
whose component is positive if the place is real. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_one (w : InfinitePlace K) (u : w.Completionˣ)
    (hu : ∀ hw : w.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hw u) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w u) = 1 :=
  absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent K <|
    Subgroup.map_connectedComponentOfOne_le (f := QuotientGroup.mk' _) QuotientGroup.continuous_mk
      ⟨_, TauCeti.GlobalNumberFields.ofCompletion_mem_connectedComponentOfOne w u hu, rfl⟩

/-- The absolute global Artin symbol of `-1` at an infinite place has order dividing two. -/
theorem absoluteGlobalArtinMap_ofCompletion_neg_one_sq (w : InfinitePlace K) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1)) ^ 2 = 1 := by
  rw [← map_pow, ← map_pow, neg_one_sq, map_one, map_one]

/-- At a real place, the absolute global Artin symbol of a negative idele concentrated there is
the symbol of `-1`. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_ofCompletion_neg_one {w : InfinitePlace K}
    (hw : w.IsReal) (u : w.Completionˣ) (hu : Completion.extensionEmbeddingOfIsReal hw u < 0) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w u) =
      absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1)) := by
  have h := absoluteGlobalArtinMap_ofCompletion_eq_one w (-u) fun hw' ↦ by
    rw [Units.val_neg, map_neg]
    exact neg_pos.mpr hu
  rw [← neg_one_mul, map_mul, map_mul] at h
  -- The symbol of `-1` is its own inverse.
  exact (eq_inv_of_mul_eq_one_right h).trans
    (inv_eq_of_mul_eq_one_right
      ((sq _).symm.trans (absoluteGlobalArtinMap_ofCompletion_neg_one_sq w)))

end InfinitePlace

section Finite

open scoped IsMulCommutative

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- The restriction of the absolute global Artin map to a finite Galois extension of number
fields is the finite global Artin map, with both maps written additively. -/
theorem decompositionRestrict_comp_absoluteGlobalArtinMap [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) :
    (MonoidHom.toAdditive (decompositionRestrict K K L)).comp
      (MonoidHom.toAdditive (absoluteGlobalArtinMap K)) = globalArtinMap K L ι := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨c, rfl⟩ := Additive.ofMul.surjective c
  rw [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply (absoluteGlobalArtinMap K),
    toMul_ofMul]
  simp only [decompositionRestrict_ofMul ι, topologicalAbelianizationCongr_absoluteGlobalArtinMap,
    ofMul_toMul, globalArtinMap_apply, globalArtinEquiv_mk]
  rw [ClassFormation.abelianizationRestrict_absoluteArtinMap]

/-- The bundled finite restriction of the absolute global Artin map, written with the
canonical choice `IsSepClosed.lift` of embedding so that it can be used by `simp`. -/
@[simp]
theorem decompositionRestrict_comp_absoluteGlobalArtinMap_lift [IsGalois K L] :
    (MonoidHom.toAdditive (decompositionRestrict K K L)).comp
      (MonoidHom.toAdditive (absoluteGlobalArtinMap K)) = globalArtinMap K L IsSepClosed.lift :=
  decompositionRestrict_comp_absoluteGlobalArtinMap K L IsSepClosed.lift

/-- On an idele class, finite restriction of the absolute global Artin symbol gives the
finite global Artin symbol for the canonical embedding `IsSepClosed.lift`. -/
@[simp]
theorem decompositionRestrict_absoluteGlobalArtinMap_apply [IsGalois K L]
    (c : IdeleClassGroup (𝓞 K) K) :
    decompositionRestrict K K L (absoluteGlobalArtinMap K c) =
      (globalArtinMap K L IsSepClosed.lift (.ofMul c)).toMul := by
  simpa only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul] using
    congrArg Additive.toMul
      (DFunLike.congr_fun (decompositionRestrict_comp_absoluteGlobalArtinMap_lift K L) (.ofMul c))

/-- **The kernel of a finite restriction of the absolute global Artin map**: restricted to a finite
normal (hence Galois) extension `L/K`, the absolute global Artin symbol of `c ∈ C_K` is trivial
exactly when `c` is a norm from `C_L`. -/
theorem decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff [Normal K L]
    (c : IdeleClassGroup (𝓞 K) K) :
    decompositionRestrict K K L (absoluteGlobalArtinMap K c) = 1 ↔
      c ∈ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  -- In characteristic zero a normal extension is separable.
  have : IsGalois K L := ⟨⟩
  rw [decompositionRestrict_absoluteGlobalArtinMap_apply, toMul_eq_one, globalArtinMap_eq_zero_iff]

/-- Restricting a representative of an absolute global Artin symbol to a finite Galois extension
gives the finite Artin symbol in the abelianization of its Galois group. -/
theorem globalArtinMap_eq_of_mk_eq_absoluteGlobalArtinMap [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K)
    {c : IdeleClassGroup (𝓞 K) K} {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = absoluteGlobalArtinMap K c) :
    globalArtinMap K L ι (.ofMul c) =
      .ofMul (Group.Abelianization.of
        (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g))) := by
  rw [← decompositionRestrict_comp_absoluteGlobalArtinMap K L ι]
  simp only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, ← hg,
    decompositionRestrict_mk_eq_restrictNormalHom_separableClosure ι]

/-- If `g` represents the absolute global Artin symbol of the idele class `c`, restricting
`g` along `ι` to the finite abelian extension `L/K` gives the Artin symbol in `Gal(L/K)`. -/
theorem ideleClassArtinMap_eq_of_mk_eq_absoluteGlobalArtinMap [IsAbelianGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) {c : IdeleClassGroup (𝓞 K) K} {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = absoluteGlobalArtinMap K c) :
    ideleClassArtinMap K L c = ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g) := by
  apply Group.Abelianization.of_injective
  rw [of_ideleClassArtinMap K L ι,
    globalArtinMap_eq_of_mk_eq_absoluteGlobalArtinMap K L ι hg, toMul_ofMul]

end Finite

/-- A homomorphism from `C_K` to `G_K^ab` is the absolute global Artin map if its restriction
to every finite abelian extension agrees with the finite global Artin map. -/
theorem eq_absoluteGlobalArtinMap_of_forall_decompositionRestrict
    {φ : IdeleClassGroup (𝓞 K) K →* Field.absoluteGaloisGroupAbelianization K}
    (hφ : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
      (ι : L →ₐ[K] SeparableClosure K),
      (MonoidHom.toAdditive (decompositionRestrict K K L)).comp (MonoidHom.toAdditive φ) =
        globalArtinMap K L ι) :
    φ = absoluteGlobalArtinMap K := by
  refine MonoidHom.ext fun c ↦ eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have := NumberField.of_module_finite K L
  simpa using congrArg Additive.toMul (DFunLike.congr_fun ((hφ L IsSepClosed.lift).trans
    (decompositionRestrict_comp_absoluteGlobalArtinMap K L IsSepClosed.lift).symm) (.ofMul c))

variable {K} in
/-- A representative of the absolute global Artin symbol can be recognized by
its restrictions to finite abelian extensions, computed over an auxiliary field. -/
theorem absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict
    {F : Type*} [Field F] [Algebra K F] [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (c : IdeleClassGroup (𝓞 K) K) (σ : Field.absoluteGaloisGroup F)
    (hσ : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L],
      (globalArtinMap K L IsSepClosed.lift (.ofMul c)).toMul =
        decompositionRestrict K F L (σ : Field.absoluteGaloisGroupAbelianization F)) :
    absoluteGlobalArtinMap K c =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have := NumberField.of_module_finite K L
  rw [decompositionRestrict_mk_mapOfAlgebra,
    decompositionRestrict_absoluteGlobalArtinMap_apply, hσ]

end TauCeti.ClassFieldTheory
