/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.FixingSubgroupModel
public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.Algebra.Algebra.Hom
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.FieldTheory.Normal.FixedField

/-!
# The map of absolute Galois groups induced by a field extension

Let `L/K` be an arbitrary field extension, not necessarily algebraic, and let
`τ : Kˢ →ₐ[K] Lˢ` be a `K`-embedding of separable closures; one always exists, since `Lˢ` is
separably closed and `Kˢ/K` is separable algebraic. Every automorphism `g` of `Lˢ` over `L` maps
`τ(Kˢ)` to itself, because `Kˢ/K` is normal, and so restricts along `τ` to an automorphism of
`Kˢ` over `K`. This gives a continuous homomorphism

```text
absoluteGaloisGroupMap τ : G_L →ₜ* G_K,   τ (absoluteGaloisGroupMap τ g x) = g (τ x).
```

For a completion `K_v` of a global field `K` it is the inclusion of the decomposition group, and
it is the group-theoretic input of the localization maps of Galois cohomology. It is the analogue,
at the separable closures on which `TauCeti.AbsoluteGaloisGroup` is built, of Mathlib's
`Field.absoluteGaloisGroup.mapOfAlgebra` for algebraic closures (María Inés de
Frutos-Fernández).

The embedding `τ` is a choice: two embeddings differ by an automorphism `h` of `Kˢ` over `K`
(`AlgHom.exists_comp_eq_of_normal`), and then the two maps differ by conjugation by `h`
(`absoluteGaloisGroupMap_comp`), which is invisible in cohomology.

The last section concerns Mathlib's map `Field.absoluteGaloisGroup.mapOfAlgebra K L` itself,
along a `K`-embedding of algebraic closures. When `L/K` is purely inseparable, that embedding is
onto, because `Lᵃˡᵍ` is algebraic over `K` and `Kᵃˡᵍ` is algebraically closed, and every
automorphism of `Lᵃˡᵍ` over `K` fixes `L`, because `L` has a single `K`-embedding into `Lᵃˡᵍ`.
So the map of absolute Galois groups is bijective, and it is an isomorphism of topological groups
`G_L ≃ₜ* G_K`: a purely inseparable extension does not change the absolute Galois group. In
particular an isomorphism of fields `e : K ≃+* L` induces an isomorphism `G_L ≃ₜ* G_K`, through
which statements about absolute Galois groups transport between isomorphic fields.

## Main definitions

* `TauCeti.absoluteGaloisGroupMap τ`: the continuous homomorphism `G_L →ₜ* G_K` along `τ`.
* `AlgHom.restrictSeparableClosure φ`: the restriction `Kˢ → Lˢ` of an embedding
  `φ : Kᵃˡᵍ → Lᵃˡᵍ` over `K`.
* `TauCeti.compSeparableClosure τ τ'`: the composite `Kˢ → Lˢ → Mˢ` of embeddings of separable
  closures in a tower `K → L → M`.
* `TauCeti.algebraicClosureAlgEquiv K L`: for `L/K` algebraic, the embedding `Kᵃˡᵍ → Lᵃˡᵍ` as an
  isomorphism over `K`.
* `TauCeti.absoluteGaloisGroupMapOfAlgebraEquiv K L`: for a purely inseparable extension `L/K`,
  Mathlib's map `Field.absoluteGaloisGroup.mapOfAlgebra K L` as an isomorphism `G_L ≃ₜ* G_K`.
* `TauCeti.absoluteGaloisGroupMapEquiv e`: for an isomorphism of fields `e : K ≃+* L`, Mathlib's
  map `Field.absoluteGaloisGroup.map e` as an isomorphism `G_L ≃ₜ* G_K`.

## Main results

* `TauCeti.absoluteGaloisGroupMap_commutes`: `τ (absoluteGaloisGroupMap τ g x) = g (τ x)`.
* `AlgHom.coe_absoluteGaloisGroupMap`: the map is Mathlib's
  `IntermediateField.restrictRestrictAlgEquivMapHom` for the algebra structure on `Lˢ` given by `τ`.
* `AlgHom.mem_range_absoluteGaloisGroupMap_iff`: the image consists of the automorphisms fixing
  the elements of `Kˢ` that `τ` maps into `L`.
* `AlgHom.absoluteGaloisGroupMap_injective_of_adjoin_range_eq_top`: the map is injective if `L` and
  the image of `Kˢ` generate `Lˢ`.
* `AlgHom.apply_restrictNormalHom_eq_absoluteGaloisGroupMap`: along compatible embeddings of normal
  extensions `E/K` and `M/L`, the image of `g ∈ G_L` in `G_K` acts on `E` as `g` acts on `M`.
* `AlgHom.restrictNormalHom_absoluteGaloisGroupMap`: for `M` normal over `K` and over `L`, with
  embeddings `ι : M → Kˢ` and `κ : M → Lˢ` such that `τ ∘ ι = κ`, the images of `g ∈ G_L` in
  `Gal(M/K)` through `G_K` and through `Gal(M/L)` agree.
* `AlgHom.exists_finiteGaloisIntermediateField_comp_eq_val`: for `L/K` finite separable, every
  finite extension of `K` in `Kˢ` embeds, compatibly with `τ`, in a finite Galois extension of `L`
  in `Lˢ` that is Galois over `K`.
* `AlgHom.doubleCoset_mk_range_absoluteGaloisGroupMap_eq_mk_one`: embeddings of `Kˢ` in `Lˢ` that
  extend, on `E`, to one extension `M` of `L` lie in one double coset of the image of `G_L`.
* `IntermediateField.fixingSubgroup_le_comap_absoluteGaloisGroupMap`: if `τ` maps `E` into `F`,
  automorphisms fixing `F` pull back to automorphisms fixing `E`.
* `AlgHom.absoluteGaloisGroupMap_injective`: the map `G_L → G_K` is injective when `L/K` is
  algebraic, separable or not.
* `TauCeti.absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff`:
  for `τ` the restriction of an embedding `φ : Kᵃˡᵍ → Lᵃˡᵍ`, the map along `τ` sends `σ` to the
  automorphism of `Kᵃˡᵍ` that is intertwined with `σ` by `φ`.
* `TauCeti.absoluteGaloisGroupMap_comp`: changing `τ` by an automorphism `h` of `Kˢ` conjugates
  the map by `h`, so a character of `G_K` takes the same values along every `τ`
  (`AddMonoidHom.map_ofMul_absoluteGaloisGroupMap_eq`).
* `TauCeti.absoluteGaloisGroupMap_absoluteGaloisGroupMap`: the maps are compatible with
  composition of extensions, and `TauCeti.absoluteGaloisGroupMap_compSeparableClosure` for the
  composite embedding.
* `TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes`: Mathlib's map
  `Field.absoluteGaloisGroup.mapOfAlgebra K L g` is intertwined with `g` by the embedding of
  algebraic closures.
* `TauCeti.algebraMap_algebraicClosure_bijective`: that embedding is bijective when `L` is
  algebraic over `K`, so that the map is conjugation by it
  (`TauCeti.absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm`) and is injective
  (`TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra`).
* `TauCeti.coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm`: the map is the
  fixing-subgroup model `AlgEquiv.restrictScalarsAutCongr` along the inverse of that isomorphism.
* `TauCeti.range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup`: for a `K`-embedding
  `j : L → Kᵃˡᵍ` compatible with the embedding `Kᵃˡᵍ → Lᵃˡᵍ`, the image of the map is the subgroup
  fixing `j(L)`; this needs no separability. `TauCeti.range_absoluteGaloisGroup_mapOfAlgebra` is
  this statement for `L/K` algebraic and the embedding given by `algebraicClosureAlgEquiv K L`.
* `TauCeti.mem_range_absoluteGaloisGroup_mapOfAlgebra_iff`: an element of `G_K` is in the image of
  the map exactly when its conjugate by that embedding fixes `L`.
* `TauCeti.index_range_absoluteGaloisGroup_mapOfAlgebra`,
  `TauCeti.isOpen_range_absoluteGaloisGroup_mapOfAlgebra_iff`: for `L/K` algebraic, the index of
  the image of the map is the separable degree of `L/K`, and the image is open exactly when that
  degree is finite. In particular the index is `[L : K]` for `L/K` separable
  (`TauCeti.index_range_absoluteGaloisGroup_mapOfAlgebra_eq_finrank`), and the image is open for
  `L/K` finite (`TauCeti.isOpen_range_absoluteGaloisGroup_mapOfAlgebra`).
* `TauCeti.mem_range_absoluteGaloisGroup_mapOfAlgebra_iff_of_adjoin_eq_top`: for `L/K` algebraic,
  membership in the image of the map is tested on a set of generators of `L/K`.
* `TauCeti.exists_rootTower_forall_mem_range_absoluteGaloisGroup_mapOfAlgebra_iff`: for `L/K`
  generated by a root tower of an element of `K`, the image of the map is the pointwise stabilizer
  of a root tower of that element in `Kᵃˡᵍ`.
* `TauCeti.bijective_absoluteGaloisGroup_mapOfAlgebra`: the map is bijective along a purely
  inseparable extension, and `TauCeti.bijective_absoluteGaloisGroup_map` along an isomorphism of
  fields.
* `TauCeti.exists_intertwining_absoluteGaloisGroup_map`: Mathlib's map
  `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures that
  extends `f`.
* `TauCeti.exists_absoluteGaloisGroupMap_eq_map`: read on separable closures, Mathlib's map is
  `absoluteGaloisGroupMap τ` for an embedding `τ : Kˢ →ₐ[K] Lˢ`, and
  `TauCeti.exists_conj_absoluteGaloisGroupMap`: it is conjugate to the map along every such `τ`.
* `TauCeti.exists_absoluteGaloisGroup_map_eq_conj`: Mathlib's map `Field.absoluteGaloisGroup.map f`,
  which chooses an embedding of algebraic closures, is conjugate to the map along any other
  embedding, and `TauCeti.exists_absoluteGaloisGroup_map_comp_eq_conj`: the map along a composite
  `K → L → M` is conjugate to the composite of the maps.
* `IntermediateField.nonempty_algHom_of_forall_absoluteGaloisGroup_map`: a separable intermediate
  field of `Kᵃˡᵍ/K` that is fixed by the image of `G_L` in `G_K` embeds into `L` over `K`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.IntermediateField

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- **The map of absolute Galois groups along an extension `L/K`**, given a `K`-embedding
`τ : Kˢ →ₐ[K] Lˢ` of separable closures: an automorphism `g` of `Lˢ` over `L` is in particular
an automorphism over `K`, and it restricts along `τ` to the automorphism of the normal extension
`Kˢ/K` intertwined with `g` by `τ` (`absoluteGaloisGroupMap_commutes`). It is continuous for the
Krull topologies, because restriction of scalars and restriction along `τ` are. -/
def absoluteGaloisGroupMap (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K where
  toMonoidHom := τ.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)
  continuous_toFun := τ.continuous_restrictNormalHom.comp
    (AlgEquiv.continuous_restrictScalarsHom K L (SeparableClosure L))

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- `absoluteGaloisGroupMap τ g` is intertwined with `g` by `τ`. -/
@[simp]
theorem absoluteGaloisGroupMap_commutes (g : AbsoluteGaloisGroup L) (x : SeparableClosure K) :
    τ (absoluteGaloisGroupMap τ g x) = g (τ x) :=
  τ.restrictNormalHom_commutes _ x

/-- If an embedding of separable closures maps `E` into `F`, then fixing `F` implies fixing
`E` after pullback along the induced map of absolute Galois groups. -/
theorem _root_.IntermediateField.fixingSubgroup_le_comap_absoluteGaloisGroupMap
    (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField L (SeparableClosure L))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (hτ : Set.MapsTo τ E F) :
    F.fixingSubgroup ≤ E.fixingSubgroup.comap
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K) := by
  intro g hg
  rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact τ.injective <| (absoluteGaloisGroupMap_commutes τ g x).trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (hτ hx))

/-- `absoluteGaloisGroupMap τ g` is the unique automorphism of `Kˢ` intertwined with `g` by `τ`. -/
theorem absoluteGaloisGroupMap_eq_iff {g : AbsoluteGaloisGroup L} {h : AbsoluteGaloisGroup K} :
    absoluteGaloisGroupMap τ g = h ↔ ∀ x, g (τ x) = τ (h x) :=
  τ.restrictNormalHom_eq_iff

/-- **The absolute Galois group of an algebraic extension embeds in that of the base**: for `L/K`
algebraic, not necessarily separable, the map `G_L → G_K` along any `K`-embedding `Kˢ → Lˢ` is
injective. The corresponding statement for Mathlib's map between the automorphism groups of
algebraic closures is `TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra`. -/
theorem _root_.AlgHom.absoluteGaloisGroupMap_injective [Algebra.IsAlgebraic K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (absoluteGaloisGroupMap τ) := by
  -- `Lˢ` is an algebra over `Kˢ` through `τ`, so `algebraMap Kˢ Lˢ` is `τ` by definition
  let := (τ : SeparableClosure K →+* SeparableClosure L).toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  have : Algebra.IsAlgebraic K (SeparableClosure L) := .trans K L _
  -- `Lˢ` is algebraic over the separably closed field `Kˢ`, so it is purely inseparable over it and
  -- has only one endomorphism over it; an automorphism with trivial image is such an endomorphism
  have : Algebra.IsAlgebraic (SeparableClosure K) (SeparableClosure L) := .tower_top (K := K) _
  refine (injective_iff_map_eq_one _).2 fun g hg ↦ ?_
  let g' : SeparableClosure L →ₐ[SeparableClosure K] SeparableClosure L :=
    { (g : SeparableClosure L →+* SeparableClosure L) with
      commutes' := (absoluteGaloisGroupMap_eq_iff τ).1 hg }
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun (Subsingleton.elim g' (AlgHom.id _ _)) x

/-- If `Lˢ` is an algebra over `Kˢ` through `τ`, then `absoluteGaloisGroupMap τ` is Mathlib's
restriction map `Gal(Lˢ/L) → Gal(Kˢ/K)`. -/
theorem _root_.AlgHom.coe_absoluteGaloisGroupMap
    [Algebra (SeparableClosure K) (SeparableClosure L)]
    [IsScalarTower K (SeparableClosure K) (SeparableClosure L)]
    (hτ : ∀ x, algebraMap (SeparableClosure K) (SeparableClosure L) x = τ x) :
    ⇑(absoluteGaloisGroupMap τ) =
      restrictRestrictAlgEquivMapHom K (SeparableClosure K) L (SeparableClosure L) :=
  funext fun g ↦ (absoluteGaloisGroupMap_eq_iff τ).2 fun x ↦ by
    rw [← hτ, ← hτ, algebraMap_restrictRestrictAlgEquivMapHom_apply]

/-- **The image of the map of absolute Galois groups**: an automorphism of `Kˢ` over `K` lies in the
image of `G_L` exactly when it fixes the elements of `Kˢ` that `τ` maps into `L`. -/
theorem _root_.AlgHom.mem_range_absoluteGaloisGroupMap_iff {h : AbsoluteGaloisGroup K} :
    h ∈ Set.range (absoluteGaloisGroupMap τ) ↔
      ∀ x, τ x ∈ Set.range (algebraMap L (SeparableClosure L)) → h x = x := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  rw [τ.coe_absoluteGaloisGroupMap fun _ ↦ rfl, ← MonoidHom.coe_range, SetLike.mem_coe,
    range_restrictRestrictAlgEquivMapHom, IntermediateField.mem_fixingSubgroup_iff]
  -- The algebra map `Kˢ → Lˢ` is `τ`, so `x` lies in the comap of the image of `L` exactly when
  -- `τ x` comes from `L`, by definition of the comap and of the image.
  rfl

/-- If `L` and the image of `Kˢ` generate `Lˢ`, for instance if `K` is dense in the complete
nonarchimedean field `L`, then `absoluteGaloisGroupMap τ` is injective. -/
theorem _root_.AlgHom.absoluteGaloisGroupMap_injective_of_adjoin_range_eq_top
    (h : adjoin L (Set.range τ) = ⊤) : Function.Injective (absoluteGaloisGroupMap τ) := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  -- By definition of this algebra structure, the algebra map `Kˢ → Lˢ` is `τ`.
  rw [τ.coe_absoluteGaloisGroupMap fun _ ↦ rfl]
  exact restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top <|
    (AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top
      (IsScalarTower.toAlgHom K (SeparableClosure K) (SeparableClosure L))).1 h

/-- Let `M/L` and `E/K` be normal with a compatible embedding `E → M`, and let `τ : Kˢ → Lˢ` extend,
along `ι : E → Kˢ`, an embedding `ι' : M → Lˢ`. Then the image of `g ∈ G_L` in `G_K` acts on `ι(E)`
as the restriction to `E` of the automorphism of `M` that `g` induces along `ι'`. -/
theorem _root_.AlgHom.apply_restrictNormalHom_eq_absoluteGaloisGroupMap {E M : Type*} [Field E]
    [Algebra K E] [Normal K E] [Field M] [Algebra L M] [Normal L M] [Algebra K M]
    [IsScalarTower K L M] [Algebra E M] [IsScalarTower K E M] (ι : E →ₐ[K] SeparableClosure K)
    {ι' : M →ₐ[L] SeparableClosure L} {τ : SeparableClosure K →ₐ[K] SeparableClosure L}
    (hτ : ∀ x : E, τ (ι x) = ι' (algebraMap E M x)) (g : AbsoluteGaloisGroup L) (x : E) :
    ι ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)
      (ι'.restrictNormalHom g) x) = absoluteGaloisGroupMap τ g (ι x) := by
  refine τ.injective ?_
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, absoluteGaloisGroupMap_commutes, hτ, hτ,
    ← AlgHom.restrictNormalHom_commutes, MonoidHom.comp_apply, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictScalars_apply]

/-- Let `M` be an extension of `L` that is normal over `K` and over `L`, with embeddings
`ι : M → Kˢ` over `K` and `κ : M → Lˢ` over `L` such that `τ ∘ ι = κ`. Then the image of `g ∈ G_L`
in `G_K` restricts along `ι` to the automorphism of `M` to which `g` restricts along `κ`. -/
theorem _root_.AlgHom.restrictNormalHom_absoluteGaloisGroupMap {M : Type*} [Field M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [Normal K M] [Normal L M] (ι : M →ₐ[K] SeparableClosure K)
    {κ : M →ₐ[L] SeparableClosure L} {τ : SeparableClosure K →ₐ[K] SeparableClosure L}
    (hκ : ∀ x, τ (ι x) = κ x) (g : AbsoluteGaloisGroup L) :
    ι.restrictNormalHom (absoluteGaloisGroupMap τ g) =
      AlgEquiv.restrictScalarsHom K (κ.restrictNormalHom g) :=
  ι.restrictNormalHom_eq_iff.2 fun x ↦ by
    rw [← AlgHom.apply_restrictNormalHom_eq_absoluteGaloisGroupMap (M := M) ι hκ,
      AlgEquiv.restrictNormalHom_id, MonoidHom.id_comp]

/-- **Embeddings through one extension of `L` lie in one double coset.** Let `ι : E → Kˢ` be a
`K`-embedding and let `E → M` be a homomorphism to an extension `M` of `L`. If `τ ∘ ι` and
`τ ∘ s ∘ ι` both extend to `L`-embeddings `M → Lˢ`, then `s` lies in the double coset
`φ_τ(G_L) · 1 · U` for every subgroup `U` of `G_K` that contains the subgroup fixing `ι(E)`. For
`L = K_v`, these are the embeddings that read `E` through one completion `M = E_w`. -/
theorem _root_.AlgHom.doubleCoset_mk_range_absoluteGaloisGroupMap_eq_mk_one {E M : Type*} [Field E]
    [Algebra K E] [Field M] [Algebra L M] [Algebra E M] (ι : E →ₐ[K] SeparableClosure K)
    (ι' ι'₁ : M →ₐ[L] SeparableClosure L) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (hτ : ∀ x : E, τ (ι x) = ι' (algebraMap E M x)) (s : AbsoluteGaloisGroup K)
    (hs : ∀ x : E, τ (s (ι x)) = ι'₁ (algebraMap E M x)) {U : Subgroup (AbsoluteGaloisGroup K)}
    (hU : ι.fieldRange.fixingSubgroup ≤ U) :
    DoubleCoset.mk (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range U s = DoubleCoset.mk _ _ 1 := by
  -- The two embeddings of `M` differ by an automorphism `g₀` of `Lˢ`: `g₀ ∘ ι' = ι'₁`. Then `s`
  -- agrees with `φ_τ(g₀)` on `ι(E)`.
  let g₀ : AbsoluteGaloisGroup L := (ι'.equivFieldRange.symm.trans ι'₁.equivFieldRange).liftNormal _
  have hg₀ (y : M) : g₀ (ι' y) = ι'₁ y := AlgHom.liftNormal_equivFieldRange_apply ι' ι'₁ y
  have hmem : (absoluteGaloisGroupMap τ g₀)⁻¹ * s ∈ ι.fieldRange.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    have h : τ (s (ι x)) = τ (absoluteGaloisGroupMap τ g₀ (ι x)) := by
      rw [absoluteGaloisGroupMap_commutes, hs, hτ, hg₀]
    exact τ.injective h
  rw [eq_comm, DoubleCoset.eq]
  exact ⟨_, ⟨g₀, rfl⟩, _, hU hmem, by rw [mul_one]; exact (mul_inv_cancel_left _ _).symm⟩

/-- **Extensions of `L` that are Galois over `K` are cofinal in `Kˢ`.** Let `L/K` be finite
separable. For every finite extension `M` of `K` in `Kˢ` there is a finite Galois extension `N` of
`L` in `Lˢ` that is Galois over `K`, with the embedding `ι : N → Kˢ` that is inverse to `τ`, such
that the inclusion `M → Kˢ` factors through `ι`. -/
theorem _root_.AlgHom.exists_finiteGaloisIntermediateField_comp_eq_val [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (M : IntermediateField K (SeparableClosure K)) [FiniteDimensional K M] :
    ∃ (N : FiniteGaloisIntermediateField L (SeparableClosure L)) (ι : N →ₐ[K] SeparableClosure K)
      (k : M →ₐ[K] N), IsGalois K N ∧ (∀ x, τ (ι x) = x) ∧ ι.comp k = M.val := by
  have : Algebra.IsSeparable K (SeparableClosure L) := .trans K L _
  have : IsGalois K (SeparableClosure L) :=
    .of_algEquiv (AlgEquiv.ofBijective τ τ.bijective_of_isSepClosed_of_isSeparable)
  have : FiniteDimensional K (M.map τ) := (M.equivMap τ).toLinearEquiv.finiteDimensional
  obtain ⟨N, hN, hMN⟩ := (M.map τ).exists_finiteGaloisIntermediateField_isGalois_ge L
  obtain ⟨ι, hι⟩ := τ.exists_comp_eq_of_isSepClosed_of_isSeparable
    (N.toIntermediateField.val.restrictScalars K)
  replace hι (x : N) : τ (ι x) = x := DFunLike.congr_fun hι x
  have hM (x : M) : ι ⟨τ x, hMN ⟨x, x.property, rfl⟩⟩ = M.val x := τ.injective (hι _)
  obtain ⟨k, hk⟩ := (AlgHom.range_comp_left_of_injective ι ι.injective).ge fun x ↦ ⟨_, hM x⟩
  exact ⟨N, ι, k, hN, hι, hk⟩

/-- The restriction of an embedding `φ : Kᵃˡᵍ → Lᵃˡᵍ` over `K` to the separable closures: an element
of `Kᵃˡᵍ` separable over `K` has image separable over `K`, hence over `L`. -/
def _root_.AlgHom.restrictSeparableClosure (φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    SeparableClosure K →ₐ[K] SeparableClosure L :=
  let ι := φ.comp (separableClosure K (AlgebraicClosure K)).val
  ι.codRestrict ((separableClosure L (AlgebraicClosure L)).toSubalgebra.restrictScalars K)
    fun x ↦ ((Algebra.IsSeparable.isSeparable K x).map (f := ι) ι.injective).tower_top L

/-- `φ.restrictSeparableClosure` agrees with `φ` on `Kˢ`. -/
@[simp]
theorem _root_.AlgHom.coe_restrictSeparableClosure_apply
    (φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (x : SeparableClosure K) :
    (φ.restrictSeparableClosure x : AlgebraicClosure L) = φ x :=
  AlgHom.coe_codRestrict _ _ _ x

/-- **The map along the restriction of an embedding of algebraic closures.** Read on the
automorphisms of the algebraic closures, the map `G_L → G_K` along `φ.restrictSeparableClosure`
sends `σ` to the unique `g` that is intertwined with `σ` by `φ` on all of `Kᵃˡᵍ`. -/
theorem absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff
    (φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) {σ : Gal(AlgebraicClosure L/L)}
    {g : Gal(AlgebraicClosure K/K)} :
    absoluteGaloisGroupMap φ.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv L σ) =
      absoluteGaloisGroupRestrictEquiv K g ↔ ∀ x, σ (φ x) = φ (g x) := by
  have key {h : Gal(AlgebraicClosure K/K)} (hh : ∀ x, σ (φ x) = φ (h x)) :
      absoluteGaloisGroupMap φ.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv L σ) =
        absoluteGaloisGroupRestrictEquiv K h :=
    (absoluteGaloisGroupMap_eq_iff _).mpr fun x ↦ Subtype.ext <| by
      simpa only [coe_absoluteGaloisGroupRestrictEquiv_apply,
        AlgHom.coe_restrictSeparableClosure_apply] using hh x
  refine ⟨fun hg ↦ ?_, key⟩
  -- The restriction of `σ` along `φ` is intertwined with `σ`, so by `key` it is `g`.
  have h (y) : σ (φ y) = φ (φ.restrictNormalHom (AlgEquiv.restrictScalarsHom K σ) y) :=
    (φ.restrictNormalHom_commutes (AlgEquiv.restrictScalarsHom K σ) y).symm
  rwa [(absoluteGaloisGroupRestrictEquiv K).injective ((key h).symm.trans hg)] at h

/-- **Changing the embedding conjugates the map**: precomposing `τ` with an automorphism `h` of
`Kˢ` over `K` replaces `absoluteGaloisGroupMap τ g` by its conjugate `h⁻¹ * _ * h`. -/
theorem absoluteGaloisGroupMap_comp (h : AbsoluteGaloisGroup K) (g : AbsoluteGaloisGroup L) :
    absoluteGaloisGroupMap (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) g =
      h⁻¹ * absoluteGaloisGroupMap τ g * h :=
  τ.restrictNormalHom_comp h _

/-- **A character does not see the choice of embedding**: a homomorphism from `G_K` to a
commutative group, written additively, takes the same value on the images of `g ∈ G_L` along any
two embeddings `τ, τ' : Kˢ →ₐ[K] Lˢ`, because the two maps differ by conjugation. -/
theorem _root_.AddMonoidHom.map_ofMul_absoluteGaloisGroupMap_eq {A : Type*} [AddCommGroup A]
    (f : Additive (AbsoluteGaloisGroup K) →+ A) (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L)
    (g : AbsoluteGaloisGroup L) :
    f (.ofMul (absoluteGaloisGroupMap τ' g)) = f (.ofMul (absoluteGaloisGroupMap τ g)) := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  simp only [absoluteGaloisGroupMap_comp, ofMul_mul, ofMul_inv, map_add, map_neg]
  abel

/-- **The maps are compatible with composition of extensions** `K → L → M`: if `τ'' : Kˢ → Mˢ`
is the composite of `τ : Kˢ → Lˢ` and `τ' : Lˢ → Mˢ`, the map `G_M → G_K` along `τ''` is the
composite of the maps `G_M → G_L → G_K`. -/
theorem absoluteGaloisGroupMap_absoluteGaloisGroupMap {M : Type*} [Field M] [Algebra K M]
    [Algebra L M] (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)
    (τ'' : SeparableClosure K →ₐ[K] SeparableClosure M) (hτ : ∀ x, τ'' x = τ' (τ x))
    (g : AbsoluteGaloisGroup M) :
    absoluteGaloisGroupMap τ (absoluteGaloisGroupMap τ' g) = absoluteGaloisGroupMap τ'' g := by
  refine ((absoluteGaloisGroupMap_eq_iff τ'').2 fun x ↦ ?_).symm
  rw [hτ, hτ, absoluteGaloisGroupMap_commutes, absoluteGaloisGroupMap_commutes]

section Tower

variable {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)

/-- For a tower `K → L → M` of fields, a separable closure of `M` lies in the tower
`K → L → Mˢ`. -/
instance isScalarTower_separableClosure : IsScalarTower K L (SeparableClosure M) :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K M (SeparableClosure M),
      IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply L M]

/-- **The composite embedding `Kˢ → Lˢ → Mˢ`** of separable closures in a tower `K → L → M`:
`τ' : Lˢ →ₐ[L] Mˢ` is in particular `K`-linear, so it composes with `τ : Kˢ →ₐ[K] Lˢ`. -/
def compSeparableClosure : SeparableClosure K →ₐ[K] SeparableClosure M :=
  (τ'.restrictScalars K).comp τ

/-- `compSeparableClosure τ τ'` applies `τ` and then `τ'`. -/
@[simp]
theorem compSeparableClosure_apply (x : SeparableClosure K) :
    compSeparableClosure τ τ' x = τ' (τ x) := by
  rfl

/-- The map `G_M → G_K` along `compSeparableClosure τ τ'` is the composite of the maps
`G_M → G_L → G_K` along `τ'` and `τ`. -/
theorem absoluteGaloisGroupMap_compSeparableClosure (g : AbsoluteGaloisGroup M) :
    absoluteGaloisGroupMap (compSeparableClosure τ τ') g =
      absoluteGaloisGroupMap τ (absoluteGaloisGroupMap τ' g) :=
  (absoluteGaloisGroupMap_absoluteGaloisGroupMap τ τ' _ (compSeparableClosure_apply τ τ') g).symm

end Tower

/-! ### Mathlib's map along algebraic closures -/

section MapOfAlgebra

variable (K L) [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- `Field.absoluteGaloisGroup.mapOfAlgebra K L g` is intertwined with `g` by the embedding of
algebraic closures `Kᵃˡᵍ → Lᵃˡᵍ`.

The coercions to functions carry their type arguments explicitly because
`Field.absoluteGaloisGroup` is a plain definition. -/
theorem absoluteGaloisGroup_mapOfAlgebra_commutes (g : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
        (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
          (Field.absoluteGaloisGroup.mapOfAlgebra K L g) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x) :=
  AlgEquiv.restrictNormal_commutes _ _ x

variable {K L} in
/-- **A field that is fixed by the image of `G_L` embeds into `L`**: let `E/K` be
separable. If every automorphism in the image of `Field.absoluteGaloisGroup.mapOfAlgebra K L` fixes
the intermediate field `E` of `Kᵃˡᵍ/K`, then `E` embeds into `L` over `K`. The extension `L/K` need
not be algebraic. -/
theorem _root_.IntermediateField.nonempty_algHom_of_forall_absoluteGaloisGroup_mapOfAlgebra
    (E : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K E]
    (hE : ∀ (g : Field.absoluteGaloisGroup L), ∀ x ∈ E,
      DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.mapOfAlgebra K L g) x = x) :
    Nonempty (E →ₐ[K] L) := by
  let φ : E →ₐ[K] AlgebraicClosure L :=
    (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)).comp E.val
  let R : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  -- The image of `E` in `Lᵃˡᵍ` is separable over `L` and fixed by `G_L`, so it lies in `L`.
  have hR (x : E) : φ x ∈ Set.range R := by
    have hsep : IsSeparable L (φ x) :=
      ((Algebra.IsSeparable.isSeparable K x).map (f := φ) φ.injective).tower_top L
    have hfix (g : Field.absoluteGaloisGroup L) :
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (φ x) = φ x :=
      (absoluteGaloisGroup_mapOfAlgebra_commutes K L g x).symm.trans
        (congrArg (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)) (hE g x x.property))
    obtain ⟨y, hy⟩ := mem_range_algebraMap_of_isSeparable_of_fixed hsep hfix
    exact ⟨y, hy⟩
  obtain ⟨j, -⟩ := (AlgHom.range_comp_left_of_injective (A := E) R R.injective).ge hR
  exact ⟨j⟩

/-- **The embedding `Kᵃˡᵍ → Lᵃˡᵍ` is bijective when `L` is algebraic over `K`**: then `Lᵃˡᵍ` is
algebraic over `K`, hence over the algebraically closed field `Kᵃˡᵍ`. -/
theorem algebraMap_algebraicClosure_bijective [Algebra.IsAlgebraic K L] :
    Function.Bijective (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)) := by
  have : Algebra.IsIntegral K (AlgebraicClosure L) := Algebra.IsIntegral.trans L
  have : Algebra.IsIntegral (AlgebraicClosure K) (AlgebraicClosure L) :=
    Algebra.IsIntegral.tower_top K
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- **The embedding `Kᵃˡᵍ → Lᵃˡᵍ` as an isomorphism over `K`**, for `L/K` algebraic
(`algebraMap_algebraicClosure_bijective`). Conjugation by it carries the automorphisms of `Lᵃˡᵍ`
over `L` into `G_K`; this is `Field.absoluteGaloisGroup.mapOfAlgebra K L`. -/
def algebraicClosureAlgEquiv [Algebra.IsAlgebraic K L] :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom K _ _) (algebraMap_algebraicClosure_bijective K L)

/-- `algebraicClosureAlgEquiv K L` is the embedding `Kᵃˡᵍ → Lᵃˡᵍ` on elements. -/
@[simp]
theorem algebraicClosureAlgEquiv_apply [Algebra.IsAlgebraic K L] (x : AlgebraicClosure K) :
    algebraicClosureAlgEquiv K L x = algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x :=
  (AlgEquiv.ofBijective_apply _ _ x).trans
    (congrFun (IsScalarTower.coe_toAlgHom' K (AlgebraicClosure K) (AlgebraicClosure L)) x)

/-- The inverse of `algebraicClosureAlgEquiv K L` undoes the embedding `Kᵃˡᵍ → Lᵃˡᵍ`. -/
@[simp]
theorem algebraicClosureAlgEquiv_symm_algebraMap [Algebra.IsAlgebraic K L]
    (x : AlgebraicClosure K) :
    (algebraicClosureAlgEquiv K L).symm (algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x) =
      x :=
  (AlgEquiv.symm_apply_eq _).2 (algebraicClosureAlgEquiv_apply K L x).symm

/-- **`Field.absoluteGaloisGroup.mapOfAlgebra K L g` is the conjugate of `g` by
`algebraicClosureAlgEquiv K L`**: for `L/K` algebraic, it acts on `Kᵃˡᵍ` as `g` acts on `Lᵃˡᵍ`
through that isomorphism. -/
theorem absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm
    [Algebra.IsAlgebraic K L] (g : Field.absoluteGaloisGroup L) (y : AlgebraicClosure L) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (Field.absoluteGaloisGroup.mapOfAlgebra K L g)
        ((algebraicClosureAlgEquiv K L).symm y) =
      (algebraicClosureAlgEquiv K L).symm (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g y) := by
  rw [AlgEquiv.eq_symm_apply, algebraicClosureAlgEquiv_apply,
    absoluteGaloisGroup_mapOfAlgebra_commutes, ← algebraicClosureAlgEquiv_apply,
    AlgEquiv.apply_symm_apply]

/-- **`Field.absoluteGaloisGroup.mapOfAlgebra K L` is the fixing-subgroup model along
`(algebraicClosureAlgEquiv K L)⁻¹`**: for `L/K` algebraic, `mapOfAlgebra K L g` is the image of `g`
under `AlgEquiv.restrictScalarsAutCongr L (algebraicClosureAlgEquiv K L).symm`, the isomorphism of
`G_L` onto the subgroup of `G_K` fixing the image of `L` that conjugates by that inverse. -/
theorem coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm [Algebra.IsAlgebraic K L]
    (g : Field.absoluteGaloisGroup L) :
    ((algebraicClosureAlgEquiv K L).symm.restrictScalarsAutCongr L g : Gal(AlgebraicClosure K/K)) =
      Field.absoluteGaloisGroup.mapOfAlgebra K L g :=
  -- `Field.absoluteGaloisGroup L` is a plain definition, so `g` is read as an automorphism of
  -- `Lᵃˡᵍ` over `L` by definitional unfolding, and the goal is closed by `Eq.trans` rather than
  -- `rw`.
  AlgEquiv.ext fun y ↦ (AlgEquiv.restrictScalarsAutCongr_apply_apply L _ g y).trans <|
    (absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm K L g _).symm.trans <|
      congrArg _ ((algebraicClosureAlgEquiv K L).symm_apply_apply y)

/-- **Along an algebraic extension the map of absolute Galois groups is injective**: for `L/K`
algebraic, `Field.absoluteGaloisGroup.mapOfAlgebra K L : G_L → G_K` is injective, because it is the
isomorphism `AlgEquiv.restrictScalarsAutCongr L (algebraicClosureAlgEquiv K L).symm` onto a
subgroup followed by the inclusion. -/
theorem injective_absoluteGaloisGroup_mapOfAlgebra [Algebra.IsAlgebraic K L] :
    Function.Injective (Field.absoluteGaloisGroup.mapOfAlgebra K L) := fun g₁ g₂ hg ↦
  ((algebraicClosureAlgEquiv K L).symm.restrictScalarsAutCongr L).injective <| Subtype.ext <| by
    rw [coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm,
      coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm, hg]

variable {K L} in
/-- **The image of `G_L` under Mathlib's map is the fixing subgroup of `L`**: for a `K`-embedding
`j : L → Kᵃˡᵍ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, the image of
`Field.absoluteGaloisGroup.mapOfAlgebra K L` is the subgroup of `G_K` fixing `j(L)`. The inverse of
`algebraicClosureAlgEquiv K L` restricts to `j` on `L`, so this is the image of
`AlgEquiv.restrictScalarsAutCongr` along it. No separability of `L/K` is needed. -/
theorem range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup (j : L →ₐ[K] AlgebraicClosure K)
    (hj : ∀ x : L, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (j x) =
      algebraMap L (AlgebraicClosure L) x) :
    (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range = j.fieldRange.fixingSubgroup := by
  have := Algebra.IsAlgebraic.of_injective j j.injective
  let ι := (algebraicClosureAlgEquiv K L).symm
  -- `ι` restricts to `j` on `L`.
  obtain rfl : (ι : AlgebraicClosure L →ₐ[K] AlgebraicClosure K).comp
      (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) = j :=
    AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.toAlgHom_apply]
      exact (congrArg ι (hj x)).symm.trans (algebraicClosureAlgEquiv_symm_algebraMap K L _)
  ext h
  refine ⟨?_, fun hh ↦ ⟨(ι.restrictScalarsAutCongr L).symm ⟨h, hh⟩, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm K L g ▸
      (ι.restrictScalarsAutCongr L g).property
  · exact (coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm K L _).symm.trans
      (congrArg Subtype.val ((ι.restrictScalarsAutCongr L).apply_symm_apply ⟨h, hh⟩))

/-- **The image of `G_L` in `G_K` for `L/K` algebraic** is the subgroup fixing the image of `L` in
`Kᵃˡᵍ` under the inverse of `algebraicClosureAlgEquiv K L`. This is
`range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup` for that embedding. -/
theorem range_absoluteGaloisGroup_mapOfAlgebra [Algebra.IsAlgebraic K L] :
    (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range =
      (((algebraicClosureAlgEquiv K L).symm : AlgebraicClosure L →ₐ[K] AlgebraicClosure K).comp
        (IsScalarTower.toAlgHom K L (AlgebraicClosure L))).fieldRange.fixingSubgroup :=
  range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup _ fun _ ↦
    (algebraicClosureAlgEquiv_apply K L _).symm.trans
      ((algebraicClosureAlgEquiv K L).apply_symm_apply _)

/-- **The image of `G_L` in `G_K` is the set of elements whose conjugate fixes `L`**: for `L/K`
algebraic and `φ : Kᵃˡᵍ → Lᵃˡᵍ` the embedding, `h ∈ G_K` is in the image of
`Field.absoluteGaloisGroup.mapOfAlgebra K L` exactly when `φ (h y) = φ y` whenever `φ y` lies in
the image of `L`. This is `range_absoluteGaloisGroup_mapOfAlgebra` on elements. -/
theorem mem_range_absoluteGaloisGroup_mapOfAlgebra_iff [Algebra.IsAlgebraic K L]
    {h : Field.absoluteGaloisGroup K} :
    h ∈ (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range ↔
      ∀ (x : L) (y : AlgebraicClosure K),
        algebraMap (AlgebraicClosure K) (AlgebraicClosure L) y =
            algebraMap L (AlgebraicClosure L) x →
          algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
              (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) h y) =
            algebraMap L (AlgebraicClosure L) x := by
  let E := algebraicClosureAlgEquiv K L
  -- `E⁻¹` sends `x ∈ L` to the preimage of `x` in `Kᵃˡᵍ`.
  have hE (x : L) : algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
      (E.symm (algebraMap L (AlgebraicClosure L) x)) = algebraMap L (AlgebraicClosure L) x := by
    rw [← algebraicClosureAlgEquiv_apply, AlgEquiv.apply_symm_apply]
  rw [range_absoluteGaloisGroup_mapOfAlgebra K L]
  refine ⟨fun hh x y hy ↦ ?_, fun hh ↦ (mem_fixingSubgroup_iff _ h).2 fun _ ⟨x, hx⟩ ↦ ?_⟩
  · obtain rfl : y = E.symm (algebraMap L (AlgebraicClosure L) x) := by
      rw [← hy, algebraicClosureAlgEquiv_symm_algebraMap]
    exact (congrArg _ ((mem_fixingSubgroup_iff _ h).1 hh _ ⟨x, rfl⟩)).trans hy
  · subst hx
    exact (algebraMap_algebraicClosure_bijective K L).1 ((hh x _ (hE x)).trans (hE x).symm)

/-- **The image of `G_L` in `G_K` is tested on generators of `L`**: if the set `S` generates the
algebraic extension `L/K`, then `h ∈ G_K` is in the image of
`Field.absoluteGaloisGroup.mapOfAlgebra K L` exactly when it fixes the image of `S` in `Kᵃˡᵍ` under
the inverse of `algebraicClosureAlgEquiv K L`. -/
theorem mem_range_absoluteGaloisGroup_mapOfAlgebra_iff_of_adjoin_eq_top [Algebra.IsAlgebraic K L]
    {S : Set L} (hS : adjoin K S = ⊤) {h : Field.absoluteGaloisGroup K} :
    h ∈ (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range ↔
      ∀ y ∈ S, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) h
          ((algebraicClosureAlgEquiv K L).symm (algebraMap L (AlgebraicClosure L) y)) =
        (algebraicClosureAlgEquiv K L).symm (algebraMap L (AlgebraicClosure L) y) := by
  let h' : Gal(AlgebraicClosure K/K) := h
  let j : L →ₐ[K] AlgebraicClosure K :=
    ((algebraicClosureAlgEquiv K L).symm : AlgebraicClosure L →ₐ[K] AlgebraicClosure K).comp
      (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  have hj : j.fieldRange = adjoin K (j '' S) := by
    rw [AlgHom.fieldRange_eq_map, ← hS, adjoin_map]
  have hfix : h' ∈ j.fieldRange.fixingSubgroup ↔ ∀ z ∈ j '' S, h' • z = z := by
    rw [hj, IntermediateField.mem_fixingSubgroup_iff]
    exact forall_mem_adjoin_smul_eq_self_iff K (S := j '' S) h'
  rw [range_absoluteGaloisGroup_mapOfAlgebra K L]
  exact hfix.trans Set.forall_mem_image

variable {K L} in
/-- **The image of `G_L` in `G_K` for `L` generated by a root tower**: if `L/K` is generated by an
`a`-power root tower of `π ∈ K`, then there is an `a`-power root tower of `π` in `Kᵃˡᵍ` whose
pointwise stabilizer is the image of `Field.absoluteGaloisGroup.mapOfAlgebra K L`. -/
theorem exists_rootTower_forall_mem_range_absoluteGaloisGroup_mapOfAlgebra_iff {π : K} {a : ℕ}
    {y : ℕ → L} (hy0 : y 0 = algebraMap K L π) (hy : ∀ n, y (n + 1) ^ a = y n)
    (htop : adjoin K (Set.range y) = ⊤) :
    ∃ x : ℕ → AlgebraicClosure K, x 0 = algebraMap K (AlgebraicClosure K) π ∧
      (∀ n, x (n + 1) ^ a = x n) ∧ ∀ g : Gal(AlgebraicClosure K/K),
        g ∈ Set.range (Field.absoluteGaloisGroup.mapOfAlgebra K L) ↔ ∀ n, g (x n) = x n := by
  have hint (n : ℕ) : IsIntegral K (y n) := by
    -- For `a = 0` the tower is constant with value `1`.
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact hy n ▸ pow_zero (y (n + 1)) ▸ isIntegral_one
    induction n with
    | zero => exact hy0 ▸ isIntegral_algebraMap
    | succ n ih => exact .of_pow ha (hy n ▸ ih)
  have : Algebra.IsAlgebraic K L :=
    IntermediateField.isAlgebraic_of_adjoin_eq_top htop (Set.forall_mem_range.2 hint)
  refine ⟨fun n ↦ (algebraicClosureAlgEquiv K L).symm (algebraMap L (AlgebraicClosure L) (y n)),
    ?_, fun n ↦ ?_, fun g ↦ ?_⟩
  · simp only [hy0, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  · simp only [← map_pow, hy]
  · exact (mem_range_absoluteGaloisGroup_mapOfAlgebra_iff_of_adjoin_eq_top K L htop).trans
      Set.forall_mem_range

/-- **The index of the image of `G_L` in `G_K` is the separable degree of `L/K`**, for `L/K`
algebraic; both are `0` when infinite. The cosets of the image are the `K`-embeddings of `L` into
`Kᵃˡᵍ`. -/
@[simp]
theorem index_range_absoluteGaloisGroup_mapOfAlgebra [Algebra.IsAlgebraic K L] :
    (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range.index = Field.finSepDegree K L := by
  rw [range_absoluteGaloisGroup_mapOfAlgebra K L,
    Field.finSepDegree_eq_of_isAlgClosed K L (AlgebraicClosure K)]
  exact Nat.card_congr (FieldTheory.fixingSubgroupQuotientEquivAlgHom _)

/-- **The image of `G_L` in `G_K` has index `[L : K]`** for a separable algebraic extension `L/K`,
for instance for `L/K` algebraic over a perfect field; both sides are `0` when `L/K` is infinite. -/
theorem index_range_absoluteGaloisGroup_mapOfAlgebra_eq_finrank [Algebra.IsSeparable K L] :
    (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range.index = Module.finrank K L := by
  rw [index_range_absoluteGaloisGroup_mapOfAlgebra,
    Field.finSepDegree_eq_finrank_of_isSeparable]

/-- **The image of `G_L` in `G_K` is open exactly when the separable degree of `L/K` is finite**,
for `L/K` algebraic: `Field.finSepDegree K L` is `0` when the separable degree is infinite. This
applies to a finite extension, separable or not, and to a finite extension of the perfection of a
finite extension of `K`. -/
theorem isOpen_range_absoluteGaloisGroup_mapOfAlgebra_iff [Algebra.IsAlgebraic K L] :
    IsOpen (Set.range (Field.absoluteGaloisGroup.mapOfAlgebra K L)) ↔
      Field.finSepDegree K L ≠ 0 := by
  let R := (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
    Field.absoluteGaloisGroup K).range
  have hR : (R : Set (Field.absoluteGaloisGroup K)) =
      Set.range (Field.absoluteGaloisGroup.mapOfAlgebra K L) := MonoidHom.coe_range _
  rw [← index_range_absoluteGaloisGroup_mapOfAlgebra K L, ← hR]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := R.quotient_finite_of_isOpen h
    exact R.index_ne_zero_of_finite
  · have : R.FiniteIndex := ⟨h⟩
    refine R.isOpen_of_isClosed_of_finiteIndex ?_
    rw [hR]
    exact (isCompact_range (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous).isClosed

/-- **The image of `G_L` in `G_K` is open** for a finite extension `L/K`, separable or not. -/
theorem isOpen_range_absoluteGaloisGroup_mapOfAlgebra [FiniteDimensional K L] :
    IsOpen ((Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range : Set (Field.absoluteGaloisGroup K)) :=
  (isOpen_range_absoluteGaloisGroup_mapOfAlgebra_iff K L).2 (NeZero.ne _)

/-- **Along a purely inseparable extension the map of absolute Galois groups is bijective**: for
`L/K` purely inseparable, `Field.absoluteGaloisGroup.mapOfAlgebra K L : G_L → G_K` is a bijection,
so a purely inseparable extension does not change the absolute Galois group. -/
theorem bijective_absoluteGaloisGroup_mapOfAlgebra [IsPurelyInseparable K L] :
    Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra K L) := by
  refine ⟨injective_absoluteGaloisGroup_mapOfAlgebra K L, fun τ ↦
    mem_range_absoluteGaloisGroup_mapOfAlgebra_iff K L |>.2 fun x y hy ↦ ?_⟩
  let E := algebraicClosureAlgEquiv K L
  -- `Field.absoluteGaloisGroup K` is a plain definition, so `τ` is read as an automorphism of
  -- `Kᵃˡᵍ` by hand.
  let τ' : Gal(AlgebraicClosure K/K) := τ
  -- The conjugate of `τ` by `E` is `L`-linear: composed with `L → Lᵃˡᵍ` it is a `K`-algebra map
  -- from the purely inseparable `L` to `Lᵃˡᵍ`, and there is only one.
  have he : ((E.symm.trans (τ'.trans E) : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) :
      AlgebraicClosure L →ₐ[K] AlgebraicClosure L).comp
      (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) =
      IsScalarTower.toAlgHom K L (AlgebraicClosure L) :=
    Subsingleton.elim _ _
  have hy' : E.symm (algebraMap L (AlgebraicClosure L) x) = y := by
    rw [← hy, algebraicClosureAlgEquiv_symm_algebraMap]
  have hx := DFunLike.congr_fun he x
  rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, hy', algebraicClosureAlgEquiv_apply] at hx
  exact hx

/-- **A purely inseparable extension does not change the absolute Galois group**: for `L/K` purely
inseparable, Mathlib's continuous map `Field.absoluteGaloisGroup.mapOfAlgebra K L : G_L → G_K` is
bijective (`bijective_absoluteGaloisGroup_mapOfAlgebra`), hence a homeomorphism, as `G_L` is compact
and `G_K` is Hausdorff. -/
def absoluteGaloisGroupMapOfAlgebraEquiv [IsPurelyInseparable K L] :
    Field.absoluteGaloisGroup L ≃ₜ* Field.absoluteGaloisGroup K where
  toMulEquiv := MulEquiv.ofBijective (Field.absoluteGaloisGroup.mapOfAlgebra K L)
    (bijective_absoluteGaloisGroup_mapOfAlgebra K L)
  continuous_toFun := (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (MulEquiv.ofBijective (Field.absoluteGaloisGroup.mapOfAlgebra K L)
      (bijective_absoluteGaloisGroup_mapOfAlgebra K L)).toEquiv)
    (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous

/-- `absoluteGaloisGroupMapOfAlgebraEquiv K L` is Mathlib's map
`Field.absoluteGaloisGroup.mapOfAlgebra K L`. -/
@[simp]
theorem absoluteGaloisGroupMapOfAlgebraEquiv_apply [IsPurelyInseparable K L]
    (g : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupMapOfAlgebraEquiv K L g = Field.absoluteGaloisGroup.mapOfAlgebra K L g :=
  (rfl)

end MapOfAlgebra

omit [Algebra K L] in
/-- **Along a bijective ring homomorphism the map of absolute Galois groups is bijective**, for
any choice of embedding of algebraic closures made by `Field.absoluteGaloisGroup.map`: a bijective
`f` makes `L` a purely inseparable extension of `K`. -/
theorem bijective_absoluteGaloisGroup_map {f : K →+* L} (hf : Function.Bijective f) :
    Function.Bijective (Field.absoluteGaloisGroup.map f) :=
  letI := f.toAlgebra
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  haveI : IsPurelyInseparable K L :=
    (AlgEquiv.ofBijective (Algebra.ofId K L) hf).isPurelyInseparable
  bijective_absoluteGaloisGroup_mapOfAlgebra K L

/-- **A field that is fixed by the image of `G_L` embeds into `L`**: let `E/K` be
separable. If every automorphism in the image of Mathlib's map `G_L → G_K` fixes the intermediate
field `E` of `Kᵃˡᵍ/K`, then `E` embeds into `L` over `K`. This is
`IntermediateField.nonempty_algHom_of_forall_absoluteGaloisGroup_mapOfAlgebra` for the embedding of
algebraic closures that `Field.absoluteGaloisGroup.map` chooses. -/
theorem _root_.IntermediateField.nonempty_algHom_of_forall_absoluteGaloisGroup_map {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsSeparable K E]
    (hE : ∀ (g : Field.absoluteGaloisGroup L), ∀ x ∈ E,
      DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map (algebraMap K L) g) x = x) :
    Nonempty (E →ₐ[K] L) := by
  -- `Field.absoluteGaloisGroup.map f` is defined as `Field.absoluteGaloisGroup.mapOfAlgebra K L`
  -- for the algebra structure `f.toAlgebra`, which for `f = algebraMap K L` is the given one.
  have h : Nonempty (@AlgHom K E L _ _ _ _ (algebraMap K L).toAlgebra) := by
    let : Algebra K L := (algebraMap K L).toAlgebra
    let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
      (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
    exact E.nonempty_algHom_of_forall_absoluteGaloisGroup_mapOfAlgebra hE
  rwa [toAlgebra_algebraMap] at h

omit [Algebra K L] in
/-- **The isomorphism of absolute Galois groups induced by an isomorphism of fields**
`e : K ≃+* L`: Mathlib's continuous map `Field.absoluteGaloisGroup.map e : G_L → G_K`, which is
bijective (`bijective_absoluteGaloisGroup_map`) and hence a homeomorphism, as `G_L` is compact
and `G_K` is Hausdorff. It is `absoluteGaloisGroupMapOfAlgebraEquiv` for the purely inseparable
extension `L/K` defined by `e`. Like `Field.absoluteGaloisGroup.map`, it goes from `G_L` to `G_K`,
and it depends on the embedding of algebraic closures over `e` chosen by
`Field.absoluteGaloisGroup.map`. -/
def absoluteGaloisGroupMapEquiv (e : K ≃+* L) :
    Field.absoluteGaloisGroup L ≃ₜ* Field.absoluteGaloisGroup K :=
  letI := e.toRingHom.toAlgebra
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  haveI : IsPurelyInseparable K L :=
    (AlgEquiv.ofBijective (Algebra.ofId K L) e.bijective).isPurelyInseparable
  absoluteGaloisGroupMapOfAlgebraEquiv K L

omit [Algebra K L] in
/-- `absoluteGaloisGroupMapEquiv e` is Mathlib's map `Field.absoluteGaloisGroup.map e`. -/
@[simp]
theorem absoluteGaloisGroupMapEquiv_apply (e : K ≃+* L) (g : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupMapEquiv e g = Field.absoluteGaloisGroup.map e.toRingHom g :=
  (rfl)

omit [Algebra K L] in
/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
that extends `f`. -/
theorem exists_intertwining_absoluteGaloisGroup_map (f : K →+* L) :
    ∃ ι : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ c, ι (algebraMap K (AlgebraicClosure K) c) = algebraMap L (AlgebraicClosure L) (f c)) ∧
      ∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        ι (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (Field.absoluteGaloisGroup.map f g) x) =
          DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (ι x) := by
  -- These are the instances with which Mathlib defines `Field.absoluteGaloisGroup.map f`.
  let : Algebra K L := f.toAlgebra
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := ι.toAlgebra
  exact ⟨ι, fun c ↦ (ι.commutes c).trans (IsScalarTower.algebraMap_apply K L _ c),
    absoluteGaloisGroup_mapOfAlgebra_commutes K L⟩

variable (K L) in
/-- **Mathlib's map of absolute Galois groups, read on separable closures**: for a field extension
`L/K` there is an embedding `τ : Kˢ →ₐ[K] Lˢ` such that the restriction to `Kˢ` of the image of
`g ∈ G_L` under `Field.absoluteGaloisGroup.map (algebraMap K L)` is the image under
`absoluteGaloisGroupMap τ` of the restriction of `g` to `Lˢ`. -/
theorem exists_absoluteGaloisGroupMap_eq_map :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure L, ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g) := by
  obtain ⟨ι, hιK, hι⟩ := exists_intertwining_absoluteGaloisGroup_map (algebraMap K L)
  let ιK : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { ι with
      commutes' := fun c ↦ (hιK c).trans (IsScalarTower.algebraMap_apply K L _ c).symm }
  exact ⟨ιK.restrictSeparableClosure, fun g ↦
    ((absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff ιK).2 fun x ↦ (hι g x).symm).symm⟩

/-- **Mathlib's map of absolute Galois groups is conjugate to the map along any embedding of
separable closures**: for every embedding `τ : Kˢ →ₐ[K] Lˢ`, the map `φ : G_L → G_K` that
corresponds to `absoluteGaloisGroupMap τ` under restriction to the separable closures is conjugate
to `Field.absoluteGaloisGroup.map (algebraMap K L)` by a fixed element of `G_K`. -/
theorem exists_conj_absoluteGaloisGroupMap
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    ∃ (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
      (h : Field.absoluteGaloisGroup K),
      (∀ g, absoluteGaloisGroupRestrictEquiv K (φ g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g)) ∧
      ∀ g, Field.absoluteGaloisGroup.map (algebraMap K L) g = h⁻¹ * φ g * h := by
  -- `φ` is the map `G_L → G_K` that corresponds to `absoluteGaloisGroupMap τ`.
  obtain ⟨φ, hφ⟩ : ∃ φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K,
      ∀ g, absoluteGaloisGroupRestrictEquiv K (φ g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g) :=
    ⟨((absoluteGaloisGroupRestrictEquiv K).symm.toContinuousMonoidHom.comp
        (absoluteGaloisGroupMap τ)).comp
          (absoluteGaloisGroupRestrictEquiv L).toContinuousMonoidHom,
      fun g ↦ (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply
        (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g))⟩
  -- Mathlib's map is realized by an embedding `τ ∘ h`, so it is conjugate to `φ`.
  obtain ⟨τ₀, hτ₀⟩ := exists_absoluteGaloisGroupMap_eq_map K L
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ₀
  refine ⟨φ, (absoluteGaloisGroupRestrictEquiv K).symm h, hφ, fun g ↦
    (absoluteGaloisGroupRestrictEquiv K).injective ?_⟩
  rw [hτ₀, absoluteGaloisGroupMap_comp, map_mul, map_mul, map_inv, hφ,
    ContinuousMulEquiv.apply_symm_apply]

section Conjugate

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- **`Field.absoluteGaloisGroup.map f` does not depend on the embedding of algebraic closures, up
to conjugation.** Let `ι : Kᵃˡᵍ → Lᵃˡᵍ` be any embedding that extends `f : K → L`, and let
`φ : G_L → G_K` be restriction along `ι`, that is `ι (φ g x) = g (ι x)`. Then Mathlib's map
`G_L → G_K` is the conjugate of `φ` by a fixed element of `G_K`. -/
theorem exists_absoluteGaloisGroup_map_eq_conj (f : K →+* L)
    (ι : AlgebraicClosure K →+* AlgebraicClosure L)
    (hι : ∀ c, ι (algebraMap K (AlgebraicClosure K) c) = algebraMap L (AlgebraicClosure L) (f c))
    (φ : Field.absoluteGaloisGroup L → Field.absoluteGaloisGroup K)
    (hφ : ∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      ι (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (φ g) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (ι x)) :
    ∃ a : Field.absoluteGaloisGroup K, ∀ g,
      Field.absoluteGaloisGroup.map f g = a⁻¹ * φ g * a := by
  obtain ⟨κ, hκ, hκg⟩ := exists_intertwining_absoluteGaloisGroup_map f
  let : Algebra K L := f.toAlgebra
  let ι' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { ι with
      commutes' := fun c ↦ (hι c).trans (IsScalarTower.algebraMap_apply K L _ c).symm }
  let κ' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { κ with
      commutes' := fun c ↦ (hκ c).trans (IsScalarTower.algebraMap_apply K L _ c).symm }
  -- The two embeddings differ by an automorphism `a` of `Kᵃˡᵍ`.
  obtain ⟨a, ha⟩ := ι'.exists_comp_eq_of_normal κ'
  have ha' (x : AlgebraicClosure K) : ι (a x) = κ x := DFunLike.congr_fun ha x
  -- `Field.absoluteGaloisGroup K` is a plain definition, so its elements are read as automorphisms
  -- of `Kᵃˡᵍ` by definitional unfolding.
  refine ⟨a, fun g ↦ AlgEquiv.ext fun x ↦ κ.injective ?_⟩
  let b : Gal(AlgebraicClosure K/K) := φ g
  have hb : ι (b (a x)) = κ (a.symm (b (a x))) :=
    (congrArg ι (a.apply_symm_apply (b (a x))).symm).trans (ha' _)
  exact (hκg g x).trans <|
    (congrArg (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g) (ha' x).symm).trans <|
      (hφ g (a x)).symm.trans hb

/-- **`Field.absoluteGaloisGroup.map` is compatible with composition up to conjugation**: for field
homomorphisms `f : K → L` and `g : L → M`, the map `G_M → G_K` of `g ∘ f` is the conjugate of the
composite `G_M → G_L → G_K` by a fixed element of `G_K`. The conjugation is there because each of
the three maps chooses its own embedding of algebraic closures. -/
theorem exists_absoluteGaloisGroup_map_comp_eq_conj (f : K →+* L) (g : L →+* M) :
    ∃ a : Field.absoluteGaloisGroup K, ∀ h,
      Field.absoluteGaloisGroup.map (g.comp f) h =
        a⁻¹ * Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map g h) * a := by
  obtain ⟨ι, hι, hιg⟩ := exists_intertwining_absoluteGaloisGroup_map f
  obtain ⟨κ, hκ, hκg⟩ := exists_intertwining_absoluteGaloisGroup_map g
  exact exists_absoluteGaloisGroup_map_eq_conj (g.comp f) (κ.comp ι)
    (fun c ↦ (congrArg κ (hι c)).trans (hκ (f c)))
    (fun h ↦ Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map g h))
    fun h x ↦ (congrArg κ (hιg _ x)).trans (hκg h (ι x))

end Conjugate

end TauCeti
