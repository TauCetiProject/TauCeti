/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Finite adelic points as a restricted product of local points

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `𝓗` be an integral model of `H` away from a *finite* set `S` of height one primes of `R`
(`TauCeti.IntegralModel.SIntegerModel`). This file proves that the coordinate projections
`p_v : G(𝔸_{K,f}) → G(K_v)` identify the finite adelic points of `G` with the restricted product
of the local points `G(K_v)` with respect to the integral points `𝓗(𝒪_v)`:
`G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), B_v]`, where `B_v = 𝓗(𝒪_v)` for `v ∉ S` and `B_v = G(K_v)` for
`v ∈ S` (`TauCeti.IntegralModel.SIntegerModel.level`). This is an isomorphism of topological
groups for the point topology on `G(𝔸_{K,f})` and the restricted-product topology on the right.

The two directions rest on the following facts.

* A finite adelic point `x` has `p_v(x) ∈ 𝓗(𝒪_v)` for almost all `v`: the values of `x` on the
  images of finitely many generators of `𝓗` are finite adeles, so they are simultaneously
  integral at almost all places, and integrality on generators is integrality
  (`SIntegerModel.eventually_finiteLocalProjection_mem_level`).
* Conversely, for every `h ∈ H` the evaluation `g ↦ g h` maps `B_v` into `𝒪_v` for almost all `v`
  (`SIntegerModel.eventually_mapsTo_level`): this holds for `h` the image of an
  element of `𝓗`, because `S` is finite, and for `h ∈ K`, because an element of `K` is integral
  at almost all places, and these generate `H` as a ring. Hence a family `(g_v)` with
  `g_v ∈ B_v` for almost all `v` defines the finite adelic point `h ↦ (g_v h)_v`.
* The integral points `𝓗(𝒪_v)` are open in `G(K_v)` (`SIntegerModel.isOpen_localPoints`), since
  `𝓗` is finitely generated and `𝒪_v` is open in `K_v`. Hence the product `∏_v B_v` is an open
  subgroup of the restricted product, and its preimage in `G(𝔸_{K,f})`, the points that are
  integral on the generators of `𝓗` at every place outside `S`, is open; on it the projections
  are continuous into the product topology. This gives continuity of the forward map at the
  identity, hence everywhere.
* Continuity of the inverse map is continuity of each evaluation, which is a map of restricted
  products along the local evaluations.

The finiteness of `S` cannot be dropped: if `S` contains every place, all restricting subgroups
are the whole groups `G(K_v)`, and the restricted product is the full product `∏_v G(K_v)`.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.isOpen_localPoints`, `SIntegerModel.isOpen_level`: the
  restricting subgroups are open.
* `TauCeti.IntegralModel.SIntegerModel.eventually_finiteLocalProjection_mem_level`: the local
  components of a finite adelic point are almost all integral.
* `TauCeti.IntegralModel.SIntegerModel.eventually_mapsTo_level`: evaluation at a coordinate
  function maps the restricting subgroups into the integers at almost all places.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductContinuousMulEquiv`: the isomorphism of
  topological groups `G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), B_v]`.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff`:
  the finite adelic points with trivial local components away from one place.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.6, pp. 6–8.
-/

public section

open IsDedekindDomain HeightOneSpectrum Filter RestrictedProduct TensorProduct Topology
open scoped RestrictedProduct

namespace TauCeti.IntegralModel.SIntegerModel

universe u

open AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The integral points of an integral model at a place outside `S` are open in the local points:
they are cut out by the integrality of the values on finitely many generators of the model. -/
theorem isOpen_localPoints (v : HeightOneSpectrum R) (hv : v ∉ S) :
    IsOpen (M.localPoints v hv : Set (LocalPoints R K H v)) := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  have : (M.localPoints v hv : Set (LocalPoints R K H v)) =
      ⋂ a ∈ t, (fun g : LocalPoints R K H v ↦ g (M.genericFiberEquiv (1 ⊗ₜ a))) ⁻¹'
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext g
    simp [M.mem_localPoints_iff_of_adjoin_eq_top v hv ht]
  rw [this]
  exact isOpen_biInter_finset fun a _ ↦ (Valued.isOpen_valuationSubring _).preimage
    (PointTopology.continuous_eval_ofConv _)

/-- The restricting subgroups of an integral model are open in the local points. -/
theorem isOpen_level (v : HeightOneSpectrum R) :
    IsOpen (M.level v : Set (LocalPoints R K H v)) := by
  by_cases hv : v ∈ S
  · simp [hv]
  · simpa [hv] using M.isOpen_localPoints v hv

/-- The restricting subgroups of an integral model are open, as an instance, so that the
restricted product `Πʳ v, [G(K_v), M.level v]` is a topological group. -/
instance fact_isOpen_level : Fact (∀ v, IsOpen (M.level v : Set (LocalPoints R K H v))) :=
  ⟨M.isOpen_level⟩

/-- A finite adelic point lies in the restricting subgroup at a place `v` if `v ∈ S` or its values
on the images of a generating family of the model are integral at `v`. -/
private theorem finiteLocalProjection_mem_level_of_adjoin_eq_top {s : Set M.coord}
    (hs : Algebra.adjoin (S.integer K) s = ⊤) {x : FiniteAdelicPoints R K H}
    {v : HeightOneSpectrum R}
    (hx : v ∉ S → ∀ a ∈ s, x (M.genericFiberEquiv (1 ⊗ₜ a)) v ∈ v.adicCompletionIntegers K) :
    finiteLocalProjection R K H v x ∈ M.level v := by
  by_cases hv : v ∈ S
  · simp [hv]
  · rw [M.level_of_notMem hv, M.mem_localPoints_iff_of_adjoin_eq_top v hv hs]
    simpa using hx hv

/-- The local components of a finite adelic point lie in the restricting subgroups at almost all
places. -/
theorem eventually_finiteLocalProjection_mem_level (x : FiniteAdelicPoints R K H) :
    ∀ᶠ v in cofinite, finiteLocalProjection R K H v x ∈ M.level v := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  filter_upwards [(eventually_all_finset t).2 fun a _ ↦
    (x (M.genericFiberEquiv (1 ⊗ₜ a))).cofinite_mem_adicCompletionIntegers] with v hv
  exact M.finiteLocalProjection_mem_level_of_adjoin_eq_top ht fun _ ↦ hv

/-- For an integral model away from a finite set `S` and every `h ∈ H`, evaluation at `h` maps
the restricting subgroup into the integers `𝒪_v` at almost all places `v`. -/
theorem eventually_mapsTo_level (hS : S.Finite) (h : H) :
    ∀ᶠ v in cofinite, Set.MapsTo (fun g : LocalPoints R K H v ↦ g h) (M.level v)
      (v.adicCompletionIntegers K) := by
  let P : H → Prop := fun h ↦ ∀ᶠ v in cofinite,
    Set.MapsTo (fun g : LocalPoints R K H v ↦ g h) (M.level v) (v.adicCompletionIntegers K)
  have hmul : ∀ h₁ h₂, P h₁ → P h₂ → P (h₁ * h₂) := fun h₁ h₂ e₁ e₂ ↦ by
    filter_upwards [e₁, e₂] with v hv₁ hv₂ g hg
    simpa using mul_mem (hv₁ hg) (hv₂ hg)
  have hadd : ∀ h₁ h₂, P h₁ → P h₂ → P (h₁ + h₂) := fun h₁ h₂ e₁ e₂ ↦ by
    filter_upwards [e₁, e₂] with v hv₁ hv₂ g hg
    simpa using add_mem (hv₁ hg) (hv₂ hg)
  have halg : ∀ c : K, P (algebraMap K H c) := fun c ↦ by
    filter_upwards [(algebraMap K (FiniteAdeleRing R K) c).cofinite_mem_adicCompletionIntegers]
      with v hv g _
    simpa only [SetLike.mem_coe, AlgHom.commutes, ← FiniteAdeleRing.algebraMap_apply_eq_algebraMap]
      using hv
  have hgen : ∀ a : M.coord, P (M.genericFiberEquiv (1 ⊗ₜ a)) := fun a ↦ by
    filter_upwards [hS.eventually_cofinite_notMem] with v hv g hg
    rw [SetLike.mem_coe, M.level_of_notMem hv, M.mem_localPoints_iff] at hg
    exact hg a
  have key : ∀ t : K ⊗[S.integer K] M.coord, P (M.genericFiberEquiv t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul c a =>
      have : c ⊗ₜ[S.integer K] a = c • (1 ⊗ₜ a) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul, Algebra.smul_def]
      exact hmul _ _ (halg c) (hgen a)
    | add t₁ t₂ e₁ e₂ => simpa only [map_add] using hadd _ _ e₁ e₂
  simpa only [BialgEquiv.apply_symm_apply] using key (M.genericFiberEquiv.symm h)

/-- The finite adele `(g_v h)_v` of a family `(g_v)` of local points lying in the restricting
subgroups at almost all places, for `h ∈ H`. -/
private noncomputable def evalAdele (hS : S.Finite) (y : Πʳ v, [LocalPoints R K H v, M.level v])
    (h : H) : FiniteAdeleRing R K :=
  mapAlong (fun v ↦ LocalPoints R K H v) (fun v ↦ v.adicCompletion K) id tendsto_id
    (A₁ := fun v ↦ (M.level v : Set (LocalPoints R K H v)))
    (A₂ := fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun v (g : LocalPoints R K H v) ↦ g h) (M.eventually_mapsTo_level hS h) y

private theorem evalAdele_apply (hS : S.Finite) (y : Πʳ v, [LocalPoints R K H v, M.level v])
    (h : H) (v : HeightOneSpectrum R) : M.evalAdele hS y h v = y v h :=
  (rfl)

/-- Evaluation at `h` is continuous from the restricted product of local points to the finite
adeles, as a map of restricted products along the local evaluations. -/
private theorem continuous_evalAdele (hS : S.Finite) (h : H) :
    Continuous fun y : Πʳ v, [LocalPoints R K H v, M.level v] ↦ M.evalAdele hS y h :=
  mapAlong_continuous (fun v ↦ LocalPoints R K H v) (fun v ↦ v.adicCompletion K) id tendsto_id
    (A₁ := fun v ↦ (M.level v : Set (LocalPoints R K H v)))
    (A₂ := fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun v (g : LocalPoints R K H v) ↦ g h) (M.eventually_mapsTo_level hS h)
    fun _ ↦ PointTopology.continuous_eval_ofConv h

/-- The finite adelic point `h ↦ (g_v h)_v` of a family of local points lying in the restricting
subgroups at almost all places, the inverse of the restricted-product comparison. -/
private noncomputable def ofRestrictedProduct (hS : S.Finite)
    (y : Πʳ v, [LocalPoints R K H v, M.level v]) : FiniteAdelicPoints R K H :=
  WithConv.toConv
    { toFun := M.evalAdele hS y
      map_one' := FiniteAdeleRing.ext K fun v ↦ by simp [evalAdele_apply]
      map_mul' h₁ h₂ := FiniteAdeleRing.ext K fun v ↦ by simp [evalAdele_apply]
      map_zero' := FiniteAdeleRing.ext K fun v ↦ by simp [evalAdele_apply]
      map_add' h₁ h₂ := FiniteAdeleRing.ext K fun v ↦ by simp [evalAdele_apply]
      commutes' c := FiniteAdeleRing.ext K fun v ↦ by
        rw [evalAdele_apply, FiniteAdeleRing.algebraMap_apply_eq_algebraMap]
        exact (y v).ofConv.commutes c }

private theorem ofRestrictedProduct_apply_apply (hS : S.Finite)
    (y : Πʳ v, [LocalPoints R K H v, M.level v]) (h : H) (v : HeightOneSpectrum R) :
    M.ofRestrictedProduct hS y h v = y v h :=
  (rfl)

private theorem continuous_ofRestrictedProduct (hS : S.Finite) :
    Continuous (M.ofRestrictedProduct hS) :=
  PointTopology.continuous_withConv_iff.2 (M.continuous_evalAdele hS)

/-- The finite adelic points whose local components all lie in the restricting subgroups form an
open set: away from `S` they are the points whose values on the images of finitely many generators
of the model are `S`-integral finite adeles. -/
theorem isOpen_setOf_forall_finiteLocalProjection_mem_level :
    IsOpen {x : FiniteAdelicPoints R K H | ∀ v, finiteLocalProjection R K H v x ∈ M.level v} := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  have : {x : FiniteAdelicPoints R K H | ∀ v, finiteLocalProjection R K H v x ∈ M.level v} =
      ⋂ a ∈ t, (fun x : FiniteAdelicPoints R K H ↦ x (M.genericFiberEquiv (1 ⊗ₜ a))) ⁻¹'
        (FiniteAdeleRing.sIntegralAdeles R K S : Set (FiniteAdeleRing R K)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe,
      FiniteAdeleRing.mem_sIntegralAdeles]
    refine ⟨fun hx a _ v hv ↦ ?_, fun hx v ↦
      M.finiteLocalProjection_mem_level_of_adjoin_eq_top ht fun hv a ha ↦ hx a ha v hv⟩
    have := (M.mem_localPoints_iff v hv).1 (M.level_of_notMem hv ▸ hx v) a
    rwa [finiteLocalProjection_apply_apply] at this
  rw [this]
  exact isOpen_biInter_finset fun a _ ↦ (FiniteAdeleRing.isOpen_sIntegralAdeles R K S).preimage
    (PointTopology.continuous_eval_ofConv _)

/-- The local components of a finite adelic point, as a homomorphism into the restricted product
of the local points. -/
private noncomputable def toRestrictedProduct :
    FiniteAdelicPoints R K H →* Πʳ v, [LocalPoints R K H v, M.level v] where
  toFun x := ⟨fun v ↦ finiteLocalProjection R K H v x,
    M.eventually_finiteLocalProjection_mem_level x⟩
  map_one' := by ext v : 1; exact map_one (finiteLocalProjection R K H v)
  map_mul' x y := by ext v : 1; exact map_mul (finiteLocalProjection R K H v) x y

private theorem toRestrictedProduct_apply (x : FiniteAdelicPoints R K H)
    (v : HeightOneSpectrum R) : M.toRestrictedProduct x v = finiteLocalProjection R K H v x :=
  (rfl)

/-- The local components are continuous into the restricted-product topology. -/
private theorem continuous_toRestrictedProduct : Continuous M.toRestrictedProduct := by
  refine continuous_of_continuousAt_one _ ?_
  -- The points with all local components in the restricting subgroups form an open neighbourhood
  -- `N` of the identity, on which the map factors through the open embedding of `Π v, B_v`.
  let N := {x : FiniteAdelicPoints R K H | ∀ v, finiteLocalProjection R K H v x ∈ M.level v}
  have hN₁ : (1 : FiniteAdelicPoints R K H) ∈ N := fun v ↦ by
    rw [map_one]
    exact one_mem _
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
    (M.isOpen_setOf_forall_finiteLocalProjection_mem_level.mem_nhds hN₁)
  have : N.domRestrict M.toRestrictedProduct = structureMap (fun v ↦ LocalPoints R K H v)
      (fun v ↦ (M.level v : Set (LocalPoints R K H v))) cofinite ∘
      fun x : N ↦ fun v ↦ ⟨finiteLocalProjection R K H v x, x.property v⟩ :=
    -- both sides send `x` to the restricted-product element with components `p_v x`
    (rfl)
  rw [this]
  exact isEmbedding_structureMap.continuous.comp <| continuous_pi fun v ↦
    ((continuous_finiteLocalProjection v).comp continuous_subtypeVal).subtype_mk _

/-- **Finite adelic points as a restricted product.** For an integral model `𝓗` of `G = Spec H`
away from a finite set `S` of places, the local components `x ↦ (p_v x)_v` are an isomorphism of
topological groups `G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), B_v]`, where `B_v` is the group of integral
points `𝓗(𝒪_v)` for `v ∉ S` and all of `G(K_v)` for `v ∈ S` (Conrad, Theorem 3.6). -/
noncomputable def restrictedProductContinuousMulEquiv (hS : S.Finite) :
    FiniteAdelicPoints R K H ≃ₜ* Πʳ v, [LocalPoints R K H v, M.level v] where
  toFun := M.toRestrictedProduct
  invFun := M.ofRestrictedProduct hS
  left_inv x := WithConv.ext <| AlgHom.ext fun h ↦ FiniteAdeleRing.ext K fun v ↦ by
    simp [ofRestrictedProduct_apply_apply, toRestrictedProduct_apply]
  right_inv y := by
    ext v : 1
    exact WithConv.ext <| AlgHom.ext fun h ↦ by
      simp [ofRestrictedProduct_apply_apply, toRestrictedProduct_apply]
  map_mul' := map_mul M.toRestrictedProduct
  continuous_toFun := M.continuous_toRestrictedProduct
  continuous_invFun := M.continuous_ofRestrictedProduct hS

/-- The restricted-product comparison sends a finite adelic point to its local components. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_apply (hS : S.Finite) (x : FiniteAdelicPoints R K H)
    (v : HeightOneSpectrum R) :
    M.restrictedProductContinuousMulEquiv hS x v = finiteLocalProjection R K H v x :=
  M.toRestrictedProduct_apply x v

/-- The local component at `v` of a finite adelic point `x` has value `(x h)_v` at `h`. -/
theorem restrictedProductContinuousMulEquiv_apply_apply (hS : S.Finite)
    (x : FiniteAdelicPoints R K H) (v : HeightOneSpectrum R) (h : H) :
    M.restrictedProductContinuousMulEquiv hS x v h = x h v := by
  simp

/-- The inverse of the restricted-product comparison sends a family of local points `(g_v)` to the
finite adelic point with value `(g_v h)_v` at `h`. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_symm_apply_apply (hS : S.Finite)
    (y : Πʳ v, [LocalPoints R K H v, M.level v]) (h : H) (v : HeightOneSpectrum R) :
    (M.restrictedProductContinuousMulEquiv hS).symm y h v = y v h :=
  M.ofRestrictedProduct_apply_apply hS y h v

/-- The local component at `v` of the finite adelic point attached to a family of local points is
the member of the family at `v`. -/
@[simp]
theorem finiteLocalProjection_restrictedProductContinuousMulEquiv_symm (hS : S.Finite)
    (y : Πʳ v, [LocalPoints R K H v, M.level v]) (v : HeightOneSpectrum R) :
    finiteLocalProjection R K H v ((M.restrictedProductContinuousMulEquiv hS).symm y) = y v := by
  rw [← M.restrictedProductContinuousMulEquiv_apply hS, ContinuousMulEquiv.apply_symm_apply]

/-- A finite adelic point corresponds to the family supported at `v` with value `g` exactly when
its local component at `v` is `g` and its other local components are trivial. -/
theorem restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
    [DecidableEq (HeightOneSpectrum R)] (hS : S.Finite) {v : HeightOneSpectrum R}
    {g : LocalPoints R K H v} {x : FiniteAdelicPoints R K H} :
    (M.restrictedProductContinuousMulEquiv hS).symm (mulSingle M.level v g) = x ↔
      finiteLocalProjection R K H v x = g ∧ ∀ w ≠ v, finiteLocalProjection R K H w x = 1 := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  refine ⟨fun h ↦ ⟨?_, fun w hw ↦ ?_⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  · rw [← M.restrictedProductContinuousMulEquiv_apply hS, ← h, mulSingle_eq_same]
  · rw [← M.restrictedProductContinuousMulEquiv_apply hS, ← h, mulSingle_eq_of_ne _ _ hw]
  · ext w : 1
    rw [restrictedProductContinuousMulEquiv_apply]
    obtain rfl | hw := eq_or_ne w v
    · rw [mulSingle_eq_same, h]
    · rw [mulSingle_eq_of_ne _ _ hw, h' w hw]

end TauCeti.IntegralModel.SIntegerModel
