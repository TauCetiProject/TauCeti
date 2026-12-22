/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# Characters of the idelic roots of unity from local characters

Let `K` be a number field and `n` a natural number. The group `μ_n(𝔸_K)` of `n`-torsion ideles is
`rootsOfUnity n 𝔸[K]` with the subspace topology of the idele group. This file constructs its
continuous characters from local ones: a family of continuous characters of the groups `μ_n(K_v)`
that is trivial at almost every finite place is the family of local components of exactly one
continuous character of `μ_n(𝔸_K)`.

The group `μ_n(𝔸_K)` is infinite for `n ≥ 2`, but the character is a product over finitely many
places, so it is continuous. For uniqueness, a closed subgroup of the idele group contains an idele
as soon as it contains its local components. The values are in any Hausdorff commutative
topological monoid, and `𝓞 K` can be any Dedekind domain with fraction field `K`.

## Main results

* `NumberField.IdeleGroup.mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem`: a closed
  subgroup contains an idele if it contains the local components of the idele.
* `NumberField.IdeleGroup.rootsOfUnity_continuousMonoidHom_ext`: a continuous character of
  `μ_n(𝔸_K)` is determined by its restrictions to the groups `μ_n(K_v)`.
* `NumberField.IdeleGroup.existsUnique_rootsOfUnity_continuousMonoidHom`: the character with given
  local components.
* `NumberField.IdeleGroup.rootsOfUnity_continuousMonoidHom_apply_algebraMap`: its value on `μ_n(K)`
  is the product of the local values.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, Lemmas 3.2.1–3.2.2.
-/

public section

open Filter IsDedekindDomain NumberField
open scoped NumberField.AdeleRing RestrictedProduct

namespace NumberField.IdeleGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [NumberField K] [Algebra R K] [IsFractionRing R K]

/-- A closed subgroup of the idele group contains an idele if it contains the local components of
that idele, each extended by `1` at the other places. -/
theorem mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem
    {U : Subgroup (IdeleGroup R K)} (hU : IsClosed (U : Set (IdeleGroup R K))) {x : IdeleGroup R K}
    (hinf : ∀ w : InfinitePlace K, ofCompletion R K w (w.ideleInfiniteCoord x) ∈ U)
    (hfin : ∀ v : HeightOneSpectrum R, ofAdicCompletion R K v (v.ideleFiniteCoord x) ∈ U) :
    x ∈ U := by
  classical
  rw [← prod_ofCompletion_mul_ofFiniteIdele x]
  refine U.mul_mem (U.prod_mem fun w _ ↦ hinf w) ?_
  -- the finite part, in the restricted product of the groups `K_vˣ`
  let f := (ofFiniteIdele R K).comp
    (FiniteAdeleRing.unitsContinuousMulEquiv R K).symm.toMulEquiv.toMonoidHom
  have hf : Continuous f := (continuous_ofFiniteIdele R K).comp
    (FiniteAdeleRing.unitsContinuousMulEquiv R K).symm.continuous
  have hfe (a : (FiniteAdeleRing R K)ˣ) :
      f (FiniteAdeleRing.unitsContinuousMulEquiv R K a) = ofFiniteIdele R K a :=
    congrArg (ofFiniteIdele R K)
      ((FiniteAdeleRing.unitsContinuousMulEquiv R K).symm_apply_apply a)
  rw [← hfe]
  refine Subgroup.mem_comap.1 <|
    (U.comap f).mem_of_forall_mulSingle_mem (hU.preimage hf) fun v ↦ ?_
  have hv : RestrictedProduct.mulSingle
      (fun v : HeightOneSpectrum R ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units) v
      (FiniteAdeleRing.unitsContinuousMulEquiv R K (toFiniteIdele R K x) v) =
      FiniteAdeleRing.unitsContinuousMulEquiv R K
        (FiniteAdeleRing.unitsOfAdicCompletion K v (v.ideleFiniteCoord x)) := by
    refine RestrictedProduct.ext _ _ fun v' ↦ ?_
    obtain rfl | h := eq_or_ne v' v
    · rw [RestrictedProduct.mulSingle_eq_same,
        FiniteAdeleRing.unitsContinuousMulEquiv_unitsOfAdicCompletion]
      exact Units.ext <| by
        rw [FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply, coe_toFiniteIdele,
          HeightOneSpectrum.coe_ideleFiniteCoord]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,
        FiniteAdeleRing.unitsContinuousMulEquiv_unitsOfAdicCompletion_of_ne h]
  have hfv := ((congrArg f hv).trans (hfe _)).trans (v.ofAdicCompletion_eq_ofFiniteIdele _).symm
  exact Subgroup.mem_comap.2 ((congrArg (· ∈ U) hfv).mpr (hfin v))

/-! ### Local components of idelic roots of unity -/

/-- The component of an `n`-torsion idele at an infinite place. -/
private noncomputable def infiniteComponent (n : ℕ) (w : InfinitePlace K) :
    rootsOfUnity n 𝔸[R, K] →ₜ* rootsOfUnity n w.Completion where
  toMonoidHom := (w.ideleInfiniteCoord.comp (rootsOfUnity n 𝔸[R, K]).subtype).codRestrict
    (rootsOfUnity n w.Completion) fun ζ ↦ by
      rw [mem_rootsOfUnity, ← map_pow, rootsOfUnity.pow_eq_one, map_one]
  continuous_toFun := (w.continuous_ideleInfiniteCoord.comp continuous_subtypeVal).subtype_mk _

/-- The component of an `n`-torsion idele at a finite place. -/
private noncomputable def finiteComponent (n : ℕ) (v : HeightOneSpectrum R) :
    rootsOfUnity n 𝔸[R, K] →ₜ* rootsOfUnity n (v.adicCompletion K) where
  toMonoidHom := (v.ideleFiniteCoord.comp (rootsOfUnity n 𝔸[R, K]).subtype).codRestrict
    (rootsOfUnity n (v.adicCompletion K)) fun ζ ↦ by
      rw [mem_rootsOfUnity, ← map_pow, rootsOfUnity.pow_eq_one, map_one]
  continuous_toFun := (v.continuous_ideleFiniteCoord.comp continuous_subtypeVal).subtype_mk _

/-- **Uniqueness.** Two continuous homomorphisms from the group `μ_n(𝔸_K)` of `n`-torsion ideles to
a Hausdorff monoid are equal if they agree on `μ_n(K_v)` for every place `v`. -/
theorem rootsOfUnity_continuousMonoidHom_ext {A : Type*} [Monoid A] [TopologicalSpace A]
    [T2Space A] {n : ℕ} {ω ω' : rootsOfUnity n 𝔸[R, K] →ₜ* A}
    (hinf : ∀ (w : InfinitePlace K) (u : rootsOfUnity n w.Completion),
      ω (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) =
        ω' (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u))
    (hfin : ∀ (v : HeightOneSpectrum R) (u : rootsOfUnity n (v.adicCompletion K)),
      ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) =
        ω' (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u)) :
    ω = ω' := by
  let E : Subgroup (rootsOfUnity n 𝔸[R, K]) := ω.toMonoidHom.eqLocus ω'.toMonoidHom
  have hE : IsClosed (E : Set (rootsOfUnity n 𝔸[R, K])) :=
    isClosed_eq (map_continuous ω) (map_continuous ω')
  have hμ : IsClosed ((rootsOfUnity n 𝔸[R, K] : Subgroup (IdeleGroup R K)) :
      Set (IdeleGroup R K)) := isClosed_eq (continuous_pow n) continuous_const
  have hmap : IsClosed (E.map (rootsOfUnity n 𝔸[R, K]).subtype : Set (IdeleGroup R K)) :=
    hμ.isClosedMap_subtypeVal _ hE
  refine DFunLike.ext _ _ fun ζ ↦ ?_
  obtain ⟨ξ, hξ, h⟩ := mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem hmap
    (x := (ζ : IdeleGroup R K))
    (fun w ↦ ⟨_, hinf w (infiniteComponent n w ζ), Units.ext rfl⟩)
    (fun v ↦ ⟨_, hfin v (finiteComponent n v ζ), Units.ext rfl⟩)
  obtain rfl : ξ = ζ := Subtype.ext h
  exact hξ

section CommMonoid

variable {A : Type*} [CommMonoid A] [TopologicalSpace A] [ContinuousMul A] {n : ℕ}

/-- The product of local characters over the infinite places and a finite set `S` of finite
places. -/
private noncomputable def prodLocal (χ : ∀ w : InfinitePlace K, rootsOfUnity n w.Completion →ₜ* A)
    (ψ : ∀ v : HeightOneSpectrum R, rootsOfUnity n (v.adicCompletion K) →ₜ* A)
    (S : Finset (HeightOneSpectrum R)) : rootsOfUnity n 𝔸[R, K] →ₜ* A where
  toFun ζ := (∏ w, χ w (infiniteComponent n w ζ)) * ∏ v ∈ S, ψ v (finiteComponent n v ζ)
  map_one' := by simp only [map_one, Finset.prod_const_one, mul_one]
  map_mul' ζ ξ := by
    simp only [map_mul, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    (continuous_finsetProd _ fun w _ ↦
      (map_continuous (χ w)).comp (map_continuous (infiniteComponent n w))).mul
    (continuous_finsetProd _ fun v _ ↦
      (map_continuous (ψ v)).comp (map_continuous (finiteComponent n v)))

variable (χ : ∀ w : InfinitePlace K, rootsOfUnity n w.Completion →ₜ* A)
  (ψ : ∀ v : HeightOneSpectrum R, rootsOfUnity n (v.adicCompletion K) →ₜ* A)
  (S : Finset (HeightOneSpectrum R))

/-- The value of `prodLocal` is the product of the local values. -/
private theorem prodLocal_apply (ζ : rootsOfUnity n 𝔸[R, K]) : prodLocal χ ψ S ζ =
    (∏ w, χ w (infiniteComponent n w ζ)) * ∏ v ∈ S, ψ v (finiteComponent n v ζ) := rfl

/-- The restriction of `prodLocal` to an infinite place is the given local character. -/
private theorem prodLocal_ofCompletion (w : InfinitePlace K) (u : rootsOfUnity n w.Completion) :
    prodLocal χ ψ S (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = χ w u := by
  have h₁ : infiniteComponent n w (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = u :=
    Subtype.ext (w.ideleInfiniteCoord_ofCompletion_self _)
  have h₂ (w' : InfinitePlace K) (h : w' ≠ w) :
      infiniteComponent n w' (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = 1 :=
    Subtype.ext (w'.ideleInfiniteCoord_ofCompletion_of_ne h _)
  have h₃ (v : HeightOneSpectrum R) :
      finiteComponent n v (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = 1 :=
    Subtype.ext (v.ideleFiniteCoord_ofCompletion w _)
  rw [prodLocal_apply]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_single_of_mem w (Finset.mem_univ w)
    fun w' _ h ↦ by rw [h₂ w' h, map_one])
    (Finset.prod_eq_one fun v _ ↦ by rw [h₃, map_one])).trans ?_
  rw [h₁, mul_one]

/-- The restriction of `prodLocal` to a finite place is the given local character, if that
character is trivial outside `S`. -/
private theorem prodLocal_ofAdicCompletion {v : HeightOneSpectrum R}
    (hv : v ∉ S → ∀ u, ψ v u = 1) (u : rootsOfUnity n (v.adicCompletion K)) :
    prodLocal χ ψ S (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = ψ v u := by
  have h₁ : finiteComponent n v
      (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = u :=
    Subtype.ext (v.ideleFiniteCoord_ofAdicCompletion_self _)
  have h₂ (v' : HeightOneSpectrum R) (h : v' ≠ v) : finiteComponent n v'
      (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = 1 :=
    Subtype.ext (v'.ideleFiniteCoord_ofAdicCompletion_of_ne h _)
  have h₃ (w : InfinitePlace K) : infiniteComponent n w
      (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = 1 :=
    Subtype.ext (w.ideleInfiniteCoord_ofAdicCompletion v _)
  rw [prodLocal_apply]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun w _ ↦ by rw [h₃, map_one])
    (Finset.prod_eq_single v (fun v' _ h ↦ by rw [h₂ v' h, map_one])
      fun h ↦ by rw [h₁, hv h])).trans ?_
  rw [h₁, one_mul]

variable [T2Space A]

/-- **Characters of idelic roots of unity from local characters.** Let `χ_w` and `ψ_v` be
continuous characters of the groups `μ_n(K_w)` and `μ_n(K_v)` for the infinite places `w` and the
finite places `v`, and let `ψ_v` be trivial for almost every `v`. Then exactly one continuous
character of `μ_n(𝔸_K)` restricts to `χ_w` and `ψ_v` at every place. -/
theorem existsUnique_rootsOfUnity_continuousMonoidHom
    (hψ : ∀ᶠ v in cofinite, ∀ u, ψ v u = 1) :
    ∃! ω : rootsOfUnity n 𝔸[R, K] →ₜ* A,
      (∀ w u, ω (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = χ w u) ∧
      ∀ v u, ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = ψ v u := by
  have hS : {v | ¬∀ u, ψ v u = 1}.Finite := eventually_cofinite.1 hψ
  refine ⟨prodLocal χ ψ hS.toFinset, ⟨prodLocal_ofCompletion χ ψ _, fun v ↦
    prodLocal_ofAdicCompletion χ ψ _ fun hv ↦ not_not.1 fun h ↦ hv (hS.mem_toFinset.2 h)⟩,
    fun ω' h ↦ rootsOfUnity_continuousMonoidHom_ext (fun w u ↦ ?_) fun v u ↦ ?_⟩
  · rw [h.1, prodLocal_ofCompletion]
  · rw [h.2, prodLocal_ofAdicCompletion χ ψ _
      fun hv ↦ not_not.1 fun h' ↦ hv (hS.mem_toFinset.2 h')]

/-- **The value on `μ_n(K)` is the product of the local values.** Let `ω` be a continuous character
of `μ_n(𝔸_K)` that is trivial on `μ_n(K_v)` for the finite places `v` outside a finite set `S`. Then
its value at `x ∈ μ_n(K)` is the product of its values at the local components of `x` at the
infinite places and the places in `S`. -/
theorem rootsOfUnity_continuousMonoidHom_apply_algebraMap (ω : rootsOfUnity n 𝔸[R, K] →ₜ* A)
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v ∉ S, ∀ u : rootsOfUnity n (v.adicCompletion K),
      ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = 1)
    (x : rootsOfUnity n K) :
    ω (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x) =
      (∏ w : InfinitePlace K, ω (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n
        (restrictRootsOfUnity (algebraMap K w.Completion) n x))) *
      ∏ v ∈ S, ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n
        (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n x)) := by
  -- the restrictions of `ω` to the groups `μ_n(K_v)`
  let χ (w : InfinitePlace K) : rootsOfUnity n w.Completion →ₜ* A :=
    ω.comp ⟨restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n,
      ((continuous_ofCompletion R K w).comp continuous_subtypeVal).subtype_mk _⟩
  let ψ (v : HeightOneSpectrum R) : rootsOfUnity n (v.adicCompletion K) →ₜ* A :=
    ω.comp ⟨restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n,
      ((continuous_ofAdicCompletion R K v).comp continuous_subtypeVal).subtype_mk _⟩
  have hω : ω = prodLocal χ ψ S := rootsOfUnity_continuousMonoidHom_ext
    (fun w u ↦ (prodLocal_ofCompletion χ ψ S w u).symm)
    (fun v u ↦ (prodLocal_ofAdicCompletion χ ψ S (hS v) u).symm)
  have hinf (w : InfinitePlace K) :
      infiniteComponent n w (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x) =
        restrictRootsOfUnity (algebraMap K w.Completion) n x :=
    Subtype.ext (w.ideleInfiniteCoord_unitEmbedding (x : Kˣ))
  have hfin (v : HeightOneSpectrum R) :
      finiteComponent n v (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x) =
        restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n x :=
    Subtype.ext (v.ideleFiniteCoord_unitEmbedding (x : Kˣ))
  exact (DFunLike.congr_fun hω _).trans <| (prodLocal_apply χ ψ S _).trans <| congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun w _ ↦ congrArg (χ w) (hinf w))
    (Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) (hfin v))

end CommMonoid

end NumberField.IdeleGroup
