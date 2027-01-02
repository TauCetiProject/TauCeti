/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Character
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.NumberTheory.LocalField.MultiplicativeType
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Breve
import TauCeti.RingTheory.DedekindDomain.SInteger.Breve
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Integral points of tori at almost all places

Let `T` be a torus over a number field `K`, or more generally a group of multiplicative type, and
let `𝓣` be an integral model of `T` away from a set `S` of places. For a finite place `v` of `K` the
compact elements of `T(K_v)` form the greatest compact subgroup of `T(K_v)`. This file shows that at
almost all places `v` outside `S` this subgroup is `𝓣(𝒪_v)`. More generally, if `T` is a closed
subgroup of an affine group `G` with an integral model `𝓗`, then `T(K_v) ∩ 𝓗(𝒪_v)` is the greatest
compact subgroup of `T(K_v)` at almost all places. No smoothness or flatness of the models is
needed, and the excluded places are not specified.

Suppose that `T` splits over a finite Galois extension `L` of `K`, and let `X_*(T)` be the group of
its cocharacters over `L`. At almost all places `v`, for every place `w` of `L` above `v` with
Frobenius element `σ`, the normalized valuation of the values of the characters gives a surjective
homomorphism from `T(K_v)` to the group `X_*(T)^σ` of cocharacters fixed by `σ`, with kernel
`𝓣(𝒪_v)`. As a consequence, at these places `T(K_v) / 𝓣(𝒪_v)` is isomorphic to `X_*(T)^σ`, and the
characters of `T(K_v)` which are trivial on `𝓣(𝒪_v)` correspond to the characters of `X_*(T)^σ`; see
`TauCeti.MaxUnramifiedCompletion.torusUnramifiedCharactersEquiv` for the local statement.

For the finite adelic points, the product of the greatest compact subgroups of the groups `T(K_v)`
is the greatest compact subgroup of `T(𝔸_{K,f})`, and it is open.

## Main results

In the namespace `TauCeti.multiplicativeTypeCommHopfAlgProperty`:

* `eventually_forall_apply_mem_adicCompletionIntegers`: at almost all places a given function on `T`
  takes integral values on the compact elements of `T(K_v)`.
* `eventually_comap_localPoints_eq_generatedByCompactSubgroups`: the compact elements of `T(K_v)`
  are `T(K_v) ∩ 𝓗(𝒪_v)`, for a closed subgroup `T` of `G`.
* `eventually_isGreatest_localPoints`: `𝓣(𝒪_v)` is the greatest compact subgroup of `T(K_v)`.
* `isGreatest_productLevel_generatedByCompactSubgroups`: the greatest compact subgroup of
  `T(𝔸_{K,f})`.

In the namespace `TauCeti.MultiplicativeType`:

* `eventually_exists_surjective_and_ker_eq_localPoints`: the homomorphism from `T(K_v)` onto
  `X_*(T)^σ` with kernel `𝓣(𝒪_v)`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §9.5 (unramified
  characters of a torus).
* J. Tits, *Reductive groups over local fields*, in: Automorphic forms, representations and
  `L`-functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §1.2 and §3.9 (the greatest compact
  subgroup of a torus, and integral models at almost all places).
-/

public section

open Filter IsDedekindDomain NumberField WithConv
open TauCeti.AdelicPoints TauCeti.IntegralModel TauCeti.MultiplicativeType
open TauCeti.MaxUnramifiedCompletion
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti

universe u

variable {K : Type u} [Field K] [NumberField K] {T : FiniteTypeCommHopfAlgCat.{u, u} K}

namespace multiplicativeTypeCommHopfAlgProperty

variable (hT : multiplicativeTypeCommHopfAlgProperty K T)

include hT

/-! ### The local points -/

/-- **Integrality on the compact elements.** Let `T` be a torus over a number field `K`, or a
group of multiplicative type, and let `f` be a function on `T`. At almost all finite places `v` of
`K`, the function `f` takes values in `𝒪_v` on every compact subgroup of `T(K_v)`. -/
theorem eventually_forall_apply_mem_adicCompletionIntegers (f : T) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ t ∈ generatedByCompactSubgroups (LocalPoints (𝓞 K) K T v),
        t f ∈ v.adicCompletionIntegers K := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_groupLikeSpanned_baseChange
  have : NumberField L := .of_module_finite K L
  have hsplit := splitsOver_iff_groupLikeSpannedProperty_baseChange.mpr hL
  obtain ⟨s, hs⟩ := exists_finset_forall_apply_mem.{u} hsplit f
  filter_upwards [s.eventually_forall_liesOver_valuation_le_one (A := 𝓞 K) (B := 𝓞 L),
    (TauCeti.NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite] with v hvs hvr t ht
  obtain ⟨ι⟩ := nonempty_algHom_breve_of_notMem_ramifiedSupport (L := L) hvr
  obtain ⟨w, hw, hwι⟩ := ι.exists_heightOneSpectrum_isEquiv_comap_valuation_breve
  let _ : Algebra L (Breve (v.adicCompletion K)) := ι.toRingHom.toAlgebra
  -- The `L`-algebra structure of `Breve K_v` is defined from `ι`.
  have halg (l : L) : algebraMap L (Breve (v.adicCompletion K)) l = ι l := rfl
  have : IsScalarTower K L (Breve (v.adicCompletion K)) :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have hχ := (mem_generatedByCompactSubgroups_iff_forall_valuation_eq_one hsplit
    (ValuativeRel.valuation (Breve (v.adicCompletion K)))).mp ht
  have hmem := hs (ValuativeRel.valuation (Breve (v.adicCompletion K))).integer.toSubsemiring
    (fun l hl ↦ by
      rw [halg]
      exact (apply_mem_integer_breve_iff_of_isEquiv_comap hwι).mpr (hvs w hw l hl))
    _ fun χ ↦ (hχ χ).le
  rw [← HeightOneSpectrum.algebraMap_mem_integer_breve_iff]
  simpa using hmem

/-- **Compact elements of a closed subgroup at almost all places.** Let `G = Spec H` be an affine
group over a number field `K` with an integral model `𝓗` away from a set `S` of places. Let
`T` be a closed subgroup of `G` of multiplicative type, for instance a maximal torus. At almost all
finite places `v ∉ S`, a point of `T(K_v)` lies in `𝓗(𝒪_v)` exactly when it belongs to a compact
subgroup of `T(K_v)`. -/
theorem eventually_comap_localPoints_eq_generatedByCompactSubgroups {H : Type u} [CommRing H]
    [HopfAlgebra K H] {S : Set (HeightOneSpectrum (𝓞 K))} (M : SIntegerModel (𝓞 K) K H S)
    {π : H →ₐc[K] T} (hπ : Function.Surjective π) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      (M.localPoints v hv).comap (BialgHom.mapDomain π) =
        generatedByCompactSubgroups (LocalPoints (𝓞 K) K T v) := by
  have := M.finitePresentation
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType (S.integer K) M.coord).out
  have h := (s.eventually_all (l := cofinite)).mpr fun a _ ↦
    hT.eventually_forall_apply_mem_adicCompletionIntegers (π (M.genericFiberEquiv (1 ⊗ₜ a)))
  filter_upwards [h] with v hvs hv
  refine le_antisymm (Subgroup.le_generatedByCompactSubgroups _ ?_) fun t ht ↦ ?_
  · exact (BialgHom.isClosedEmbedding_mapDomain_of_surjective hπ).isCompact_preimage
      (M.isCompact_localPoints v hv)
  · rw [Subgroup.mem_comap, M.mem_localPoints_iff_of_adjoin_eq_top v hv hs]
    exact fun a ha ↦ by simpa using hvs a ha t ht

/-- **The integral points of a torus at almost all places**, or of a group of multiplicative type,
are the compact elements of the group of local points, for every integral model. -/
theorem eventually_localPoints_eq_generatedByCompactSubgroups {S : Set (HeightOneSpectrum (𝓞 K))}
    (M : SIntegerModel (𝓞 K) K T S) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      M.localPoints v hv = generatedByCompactSubgroups (LocalPoints (𝓞 K) K T v) := by
  filter_upwards [hT.eventually_comap_localPoints_eq_generatedByCompactSubgroups M
    (π := BialgHom.id K T) Function.surjective_id] with v h hv
  simpa [BialgHom.mapDomain_id] using h hv

/-- **The integral points of a torus are its greatest compact subgroup at almost all places**, for
every integral model. -/
theorem eventually_isGreatest_localPoints {S : Set (HeightOneSpectrum (𝓞 K))}
    (M : SIntegerModel (𝓞 K) K T S) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      IsGreatest {C : Subgroup (LocalPoints (𝓞 K) K T v) |
        IsCompact (C : Set (LocalPoints (𝓞 K) K T v))} (M.localPoints v hv) := by
  filter_upwards [hT.eventually_localPoints_eq_generatedByCompactSubgroups M] with v h hv
  rw [h hv]
  exact hT.isGreatest_generatedByCompactSubgroups

/-! ### The finite adelic points -/

/-- **The greatest compact subgroup of `T(𝔸_{K,f})`**, for a torus or a group of multiplicative type
`T`, is the product of the greatest compact subgroups of the groups `T(K_v)`. At almost all places
the factor is the group of integral points of any given model
(`eventually_localPoints_eq_generatedByCompactSubgroups` in this namespace). -/
theorem isGreatest_productLevel_generatedByCompactSubgroups :
    IsGreatest {C : Subgroup (FiniteAdelicPoints (𝓞 K) K T) |
        IsCompact (C : Set (FiniteAdelicPoints (𝓞 K) K T))}
      (productLevel fun v ↦ generatedByCompactSubgroups (LocalPoints (𝓞 K) K T v)) := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := 𝓞 K) (K := K) (H := T) ∅
  refine ⟨M.isCompact_productLevel Set.finite_empty
    (fun v ↦ hT.isGreatest_generatedByCompactSubgroups.1) ?_, fun C hC x hx ↦ ?_⟩
  · filter_upwards [hT.eventually_localPoints_eq_generatedByCompactSubgroups M] with v h
    rw [M.level_of_notMem (Set.notMem_empty v), h]
  · exact mem_productLevel.mpr fun v ↦ Subgroup.le_generatedByCompactSubgroups _
      (Subgroup.isCompact_map hC _ (continuous_finiteLocalProjection v)) ⟨x, hx, rfl⟩

/-- The greatest compact subgroup of `T(𝔸_{K,f})` is open. -/
theorem isOpen_productLevel_generatedByCompactSubgroups :
    IsOpen (productLevel fun v ↦ generatedByCompactSubgroups (LocalPoints (𝓞 K) K T v) :
      Set (FiniteAdelicPoints (𝓞 K) K T)) := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := 𝓞 K) (K := K) (H := T) ∅
  refine M.isOpen_productLevel (fun v ↦ isOpen_generatedByCompactSubgroups) ?_
  filter_upwards [hT.eventually_localPoints_eq_generatedByCompactSubgroups M] with v h
  rw [M.level_of_notMem (Set.notMem_empty v), h]

/-- The compact elements of `T(𝔸_{K,f})` are the points all of whose components are compact
elements. -/
theorem generatedByCompactSubgroups_finiteAdelicPoints :
    generatedByCompactSubgroups (FiniteAdelicPoints (𝓞 K) K T) =
      productLevel fun v ↦ generatedByCompactSubgroups (LocalPoints (𝓞 K) K T v) :=
  le_antisymm (generatedByCompactSubgroups_le_iff.mpr fun _ hC ↦
      hT.isGreatest_productLevel_generatedByCompactSubgroups.2 hC)
    (Subgroup.le_generatedByCompactSubgroups _
      hT.isGreatest_productLevel_generatedByCompactSubgroups.1)

end multiplicativeTypeCommHopfAlgProperty

/-! ### The valuation at almost all places -/

/-- **The valuation of a torus at almost all places.** Let `T` be a torus, or a group of
multiplicative type, over a number field `K` which splits over a finite Galois extension `L`, and
let `𝓣` be an integral model of `T` away from a set `S` of places. For almost all finite places
`v ∉ S`, and for every Frobenius element `σ` at a place `w` of `L` above `v`, there are an embedding
`ι` of `L` into `Breve K_v` which induces the place `w` and on which the Frobenius of `Breve K_v`
acts by `σ`, and a surjective homomorphism from `T(K_v)` to the group of cocharacters of `T` over
`L` fixed by `σ`, with kernel `𝓣(𝒪_v)`. It sends `t` to the cocharacter `χ ↦ v(χ(t))`, where the
value `χ(t)` in `Breve K_v` is formed by means of `ι`. -/
theorem MultiplicativeType.eventually_exists_surjective_and_ker_eq_localPoints {L : Type*} [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hsplit : SplitsOver K L T)
    {S : Set (HeightOneSpectrum (𝓞 K))} (M : SIntegerModel (𝓞 K) K T S) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (hv : v ∉ S) (w : HeightOneSpectrum (𝓞 L))
      (σ : L ≃ₐ[K] L), w.asIdeal.LiesOver v.asIdeal → IsArithFrobAt (𝓞 K) σ w.asIdeal →
        ∃ (ι : L →ₐ[K] Breve (v.adicCompletion K))
          (Φ : LocalPoints (𝓞 K) K T v →* fixedCocharacters T σ),
          (w.valuation L).IsEquiv
            ((ValuativeRel.valuation (Breve (v.adicCompletion K))).comap ι.toRingHom) ∧
          (∀ l, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι l) = ι (σ l)) ∧
          (∀ t (χ : CharacterGroup K L T) (u : (Breve (v.adicCompletion K))ˣ),
            Algebra.TensorProduct.lift ι ((IsScalarTower.toAlgHom K (v.adicCompletion K)
              (Breve (v.adicCompletion K))).comp t.ofConv) (fun _ _ ↦ .all _ _) χ.val = u →
            (Φ t : Multiplicative (CocharacterGroup K L T)).toAdd (.ofMul χ) =
              ((ValuativeRel.valuation (Breve (v.adicCompletion K))).normalizedValuation u).toAdd) ∧
          Function.Surjective Φ ∧ Φ.ker = M.localPoints v hv := by
  filter_upwards [hsplit.multiplicativeType.eventually_localPoints_eq_generatedByCompactSubgroups M,
    (TauCeti.NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite]
    with v h hvr hv w σ hw hσ
  obtain ⟨ι, hwι, hισ⟩ := exists_algHom_breve_of_isArithFrobAt hvr w hσ
  let _ : Algebra L (Breve (v.adicCompletion K)) := ι.toRingHom.toAlgebra
  -- The `L`-algebra structure of `Breve K_v` is defined from `ι`.
  have halg (l : L) : algebraMap L (Breve (v.adicCompletion K)) l = ι l := rfl
  have : IsScalarTower K L (Breve (v.adicCompletion K)) :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have hφ (l : L) : MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (algebraMap L _ l) =
      algebraMap L _ (σ l) := by rw [halg, halg, hισ]
  refine ⟨ι, torusValuation hsplit hφ, hwι, hισ, fun t χ u hu ↦ ?_,
    torusValuation_surjective hsplit hφ, ?_⟩
  · rw [toAdd_torusValuation_apply_ofMul]
    congr 2
    refine Units.ext ?_
    have hι : IsScalarTower.toAlgHom K L (Breve (v.adicCompletion K)) = ι := AlgHom.ext halg
    rw [← hu, val_splitPointsMulEquiv_apply, ← hι, AlgHom.mapValue_apply, ofConv_toConv]
    generalize χ.val = z
    induction z with
    | tmul l x => simp [Algebra.smul_def]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · rw [h hv, generatedByCompactSubgroups_eq_ker_torusValuation hsplit hφ]

end TauCeti
