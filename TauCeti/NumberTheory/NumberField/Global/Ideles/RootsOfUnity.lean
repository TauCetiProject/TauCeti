/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Characters of the idelic roots of unity from local characters

Let `K` be a number field and `n` a natural number. The group `μ_n(𝔸_K)` of `n`-torsion ideles is
`rootsOfUnity n 𝔸[K]` with the subspace topology of the idele group. This file constructs its
continuous characters from local ones: a family of continuous characters of the groups `μ_n(K_v)`
that is trivial at almost every finite place is the family of local components of exactly one
continuous character of `μ_n(𝔸_K)`.

The group `μ_n(𝔸_K)` is infinite for `n ≥ 2`, but the character is a product over finitely many
places, so it is continuous. For uniqueness, a closed subgroup of the idele group contains an idele
as soon as it contains its local components
(`NumberField.IdeleGroup.mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem`). The values
are in any Hausdorff commutative topological monoid, and `𝓞 K` can be any Dedekind domain with
fraction field `K`.

## Main declarations

* `NumberField.IdeleGroup.rootsOfUnityOfCompletion`,
  `NumberField.IdeleGroup.rootsOfUnityOfAdicCompletion`: the continuous inclusions of the local
  groups `μ_n(K_v)` into `μ_n(𝔸_K)`.
* `NumberField.IdeleGroup.rootsOfUnityInfiniteCoord`,
  `NumberField.IdeleGroup.rootsOfUnityFiniteCoord`: the coordinates of an `n`-torsion idele. Their
  values at ideles concentrated at one place and at principal ideles are given by lemmas such as
  `NumberField.IdeleGroup.rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofCompletion_self`.
* `NumberField.IdeleGroup.rootsOfUnityContinuousMonoidHomOfLocal_apply`: the value of the
  character with given local components at any `n`-torsion idele.
* `NumberField.IdeleGroup.rootsOfUnity_continuousMonoidHom_ext`: a continuous character of
  `μ_n(𝔸_K)` is determined by its restrictions to the groups `μ_n(K_v)`.
* `NumberField.IdeleGroup.rootsOfUnity_continuousMonoidHom_apply`: the value of a continuous
  character at any `n`-torsion idele is the product of its values at the local components.
* `NumberField.IdeleGroup.rootsOfUnityContinuousMonoidHomOfLocal`: the character with given local
  components.
* `NumberField.IdeleGroup.existsUnique_rootsOfUnity_continuousMonoidHom`: exactly one character has
  given local components.
* `NumberField.IdeleGroup.rootsOfUnity_continuousMonoidHom_apply_algebraMap`: the value of a
  character on `μ_n(K)` is the product of the local values.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, Lemmas 3.2.1–3.2.2.
-/

public section

open Filter IsDedekindDomain NumberField
open scoped NumberField.AdeleRing RestrictedProduct

namespace NumberField.IdeleGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [NumberField K] [Algebra R K] [IsFractionRing R K]

/-! ### Local components of idelic roots of unity -/

omit [NumberField K] in
/-- On an `n`-th root of unity in `K`, the diagonal embedding into the ideles is
`NumberField.IdeleGroup.unitEmbedding`. -/
@[simp]
theorem coe_restrictRootsOfUnity_algebraMap {n : ℕ} (x : rootsOfUnity n K) :
    (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x : IdeleGroup R K) =
      unitEmbedding R K (x : Kˣ) :=
  Units.ext ((restrictRootsOfUnity_coe_apply _ _).trans (Units.coe_map _ _).symm)

omit [NumberField K] in
/-- The torsion idele of an `n`-th root of unity `u` in `K_w`, for an infinite place `w`, is the
idele `NumberField.IdeleGroup.ofCompletion R K w u`. -/
@[simp]
theorem coe_restrictRootsOfUnity_ofCompletion {n : ℕ} (w : InfinitePlace K)
    (u : rootsOfUnity n w.Completion) :
    (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u : IdeleGroup R K) =
      ofCompletion R K w (u : w.Completionˣ) :=
  Units.ext ((restrictRootsOfUnity_coe_apply _ _).trans (Units.coe_map _ _).symm)

omit [NumberField K] in
/-- The torsion idele of an `n`-th root of unity `u` in `K_v`, for a finite place `v`, is the idele
`NumberField.IdeleGroup.ofAdicCompletion R K v u`. -/
@[simp]
theorem coe_restrictRootsOfUnity_ofAdicCompletion {n : ℕ} (v : HeightOneSpectrum R)
    (u : rootsOfUnity n (v.adicCompletion K)) :
    (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u : IdeleGroup R K) =
      ofAdicCompletion R K v (u : (v.adicCompletion K)ˣ) :=
  Units.ext ((restrictRootsOfUnity_coe_apply _ _).trans (Units.coe_map _ _).symm)

/-- The continuous inclusion of `μ_n(K_w)` into `μ_n(𝔸_K)`, for an infinite place `w`. -/
noncomputable def rootsOfUnityOfCompletion (n : ℕ) (w : InfinitePlace K) :
    rootsOfUnity n w.Completion →ₜ* rootsOfUnity n 𝔸[R, K] where
  toMonoidHom := restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n
  continuous_toFun := ((continuous_ofCompletion R K w).comp continuous_subtypeVal).subtype_mk _

omit [NumberField K] in
/-- The inclusion at an infinite place is the restriction of the embedding of the completion into
the adele ring. -/
@[simp]
theorem coe_rootsOfUnityOfCompletion (n : ℕ) (w : InfinitePlace K) :
    ⇑(rootsOfUnityOfCompletion (R := R) n w) =
      ⇑(restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n) :=
  (rfl)

/-- The continuous inclusion of `μ_n(K_v)` into `μ_n(𝔸_K)`, for a finite place `v`. -/
noncomputable def rootsOfUnityOfAdicCompletion (n : ℕ) (v : HeightOneSpectrum R) :
    rootsOfUnity n (v.adicCompletion K) →ₜ* rootsOfUnity n 𝔸[R, K] where
  toMonoidHom := restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n
  continuous_toFun := ((continuous_ofAdicCompletion R K v).comp continuous_subtypeVal).subtype_mk _

omit [NumberField K] in
/-- The inclusion at a finite place is the restriction of the embedding of the completion into the
adele ring. -/
@[simp]
theorem coe_rootsOfUnityOfAdicCompletion (n : ℕ) (v : HeightOneSpectrum R) :
    ⇑(rootsOfUnityOfAdicCompletion (K := K) n v) =
      ⇑(restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n) :=
  (rfl)

/-- The component of an `n`-torsion idele at an infinite place. -/
noncomputable def rootsOfUnityInfiniteCoord (n : ℕ) (w : InfinitePlace K) :
    rootsOfUnity n 𝔸[R, K] →ₜ* rootsOfUnity n w.Completion where
  toMonoidHom := restrictRootsOfUnity
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))) n
  continuous_toFun := continuous_induced_rng.2 <|
    (w.continuous_ideleInfiniteCoord.comp continuous_subtypeVal).congr fun _ ↦
      Units.ext (w.coe_ideleInfiniteCoord _)

omit [NumberField K] in
/-- The component at an infinite place is the coordinate of the idele. -/
@[simp]
theorem coe_rootsOfUnityInfiniteCoord {n : ℕ} (w : InfinitePlace K) (ζ : rootsOfUnity n 𝔸[R, K]) :
    (rootsOfUnityInfiniteCoord n w ζ : w.Completionˣ) = w.ideleInfiniteCoord (ζ : IdeleGroup R K) :=
  Units.ext (w.coe_ideleInfiniteCoord _).symm

/-- The component of an `n`-torsion idele at a finite place. -/
noncomputable def rootsOfUnityFiniteCoord (n : ℕ) (v : HeightOneSpectrum R) :
    rootsOfUnity n 𝔸[R, K] →ₜ* rootsOfUnity n (v.adicCompletion K) where
  toMonoidHom := restrictRootsOfUnity ((RestrictedProduct.evalMonoidHom _ v).comp
    (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))) n
  continuous_toFun := continuous_induced_rng.2 <|
    (v.continuous_ideleFiniteCoord.comp continuous_subtypeVal).congr fun _ ↦
      Units.ext (v.coe_ideleFiniteCoord _)

omit [NumberField K] in
/-- The component at a finite place is the coordinate of the idele. -/
@[simp]
theorem coe_rootsOfUnityFiniteCoord {n : ℕ} (v : HeightOneSpectrum R) (ζ : rootsOfUnity n 𝔸[R, K]) :
    (rootsOfUnityFiniteCoord n v ζ : (v.adicCompletion K)ˣ) =
      v.ideleFiniteCoord (ζ : IdeleGroup R K) :=
  Units.ext (v.coe_ideleFiniteCoord _).symm

omit [NumberField K] in
/-- The coordinate at `w` of a torsion idele concentrated at the infinite place `w`. -/
@[simp]
theorem rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofCompletion_self {n : ℕ}
    (w : InfinitePlace K) (u : rootsOfUnity n w.Completion) :
    rootsOfUnityInfiniteCoord n w (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = u :=
  Subtype.ext <| (coe_rootsOfUnityInfiniteCoord w _).trans <|
    (congrArg w.ideleInfiniteCoord (coe_restrictRootsOfUnity_ofCompletion w u)).trans <|
      w.ideleInfiniteCoord_ofCompletion_self _

omit [NumberField K] in
/-- The other infinite coordinates of a torsion idele concentrated at the infinite place `w`. -/
@[simp]
theorem rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofCompletion_of_ne {n : ℕ}
    {w w' : InfinitePlace K} (h : w' ≠ w) (u : rootsOfUnity n w.Completion) :
    rootsOfUnityInfiniteCoord n w' (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = 1 :=
  Subtype.ext <| (coe_rootsOfUnityInfiniteCoord w' _).trans <|
    (congrArg w'.ideleInfiniteCoord (coe_restrictRootsOfUnity_ofCompletion w u)).trans <|
      w'.ideleInfiniteCoord_ofCompletion_of_ne h _

omit [NumberField K] in
/-- The finite coordinates of a torsion idele concentrated at an infinite place. -/
@[simp]
theorem rootsOfUnityFiniteCoord_restrictRootsOfUnity_ofCompletion {n : ℕ}
    (v : HeightOneSpectrum R) (w : InfinitePlace K) (u : rootsOfUnity n w.Completion) :
    rootsOfUnityFiniteCoord n v (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = 1 :=
  Subtype.ext <| (coe_rootsOfUnityFiniteCoord v _).trans <|
    (congrArg v.ideleFiniteCoord (coe_restrictRootsOfUnity_ofCompletion w u)).trans <|
      v.ideleFiniteCoord_ofCompletion w _

omit [NumberField K] in
/-- The coordinate at `v` of a torsion idele concentrated at the finite place `v`. -/
@[simp]
theorem rootsOfUnityFiniteCoord_restrictRootsOfUnity_ofAdicCompletion_self {n : ℕ}
    (v : HeightOneSpectrum R) (u : rootsOfUnity n (v.adicCompletion K)) :
    rootsOfUnityFiniteCoord n v (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = u :=
  Subtype.ext <| (coe_rootsOfUnityFiniteCoord v _).trans <|
    (congrArg v.ideleFiniteCoord (coe_restrictRootsOfUnity_ofAdicCompletion v u)).trans <|
      v.ideleFiniteCoord_ofAdicCompletion_self _

omit [NumberField K] in
/-- The other finite coordinates of a torsion idele concentrated at the finite place `v`. -/
@[simp]
theorem rootsOfUnityFiniteCoord_restrictRootsOfUnity_ofAdicCompletion_of_ne {n : ℕ}
    {v v' : HeightOneSpectrum R} (h : v' ≠ v) (u : rootsOfUnity n (v.adicCompletion K)) :
    rootsOfUnityFiniteCoord n v' (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) =
      1 :=
  Subtype.ext <| (coe_rootsOfUnityFiniteCoord v' _).trans <|
    (congrArg v'.ideleFiniteCoord (coe_restrictRootsOfUnity_ofAdicCompletion v u)).trans <|
      v'.ideleFiniteCoord_ofAdicCompletion_of_ne h _

omit [NumberField K] in
/-- The infinite coordinates of a torsion idele concentrated at a finite place. -/
@[simp]
theorem rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofAdicCompletion {n : ℕ}
    (w : InfinitePlace K) (v : HeightOneSpectrum R) (u : rootsOfUnity n (v.adicCompletion K)) :
    rootsOfUnityInfiniteCoord n w (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) =
      1 :=
  Subtype.ext <| (coe_rootsOfUnityInfiniteCoord w _).trans <|
    (congrArg w.ideleInfiniteCoord (coe_restrictRootsOfUnity_ofAdicCompletion v u)).trans <|
      w.ideleInfiniteCoord_ofAdicCompletion v _

omit [NumberField K] in
/-- The coordinate of a principal torsion idele at an infinite place. -/
@[simp]
theorem rootsOfUnityInfiniteCoord_restrictRootsOfUnity_algebraMap {n : ℕ} (w : InfinitePlace K)
    (x : rootsOfUnity n K) :
    rootsOfUnityInfiniteCoord n w (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x) =
      restrictRootsOfUnity (algebraMap K w.Completion) n x :=
  Subtype.ext <| (coe_rootsOfUnityInfiniteCoord w _).trans <|
    (congrArg w.ideleInfiniteCoord (coe_restrictRootsOfUnity_algebraMap x)).trans <|
      (w.ideleInfiniteCoord_unitEmbedding (x : Kˣ)).trans <| Units.ext <| (Units.coe_map _ _).trans
        (restrictRootsOfUnity_coe_apply (algebraMap K w.Completion) x).symm

omit [NumberField K] in
/-- The coordinate of a principal torsion idele at a finite place. -/
@[simp]
theorem rootsOfUnityFiniteCoord_restrictRootsOfUnity_algebraMap {n : ℕ} (v : HeightOneSpectrum R)
    (x : rootsOfUnity n K) :
    rootsOfUnityFiniteCoord n v (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x) =
      restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n x :=
  Subtype.ext <| (coe_rootsOfUnityFiniteCoord v _).trans <|
    (congrArg v.ideleFiniteCoord (coe_restrictRootsOfUnity_algebraMap x)).trans <|
      (v.ideleFiniteCoord_unitEmbedding (x : Kˣ)).trans <| Units.ext <| (Units.coe_map _ _).trans
        (restrictRootsOfUnity_coe_apply (algebraMap K (v.adicCompletion K)) x).symm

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
    (fun w ↦ ⟨_, hinf w (rootsOfUnityInfiniteCoord n w ζ),
      (coe_restrictRootsOfUnity_ofCompletion w _).trans
        (congrArg (ofCompletion R K w) (coe_rootsOfUnityInfiniteCoord w ζ))⟩)
    (fun v ↦ ⟨_, hfin v (rootsOfUnityFiniteCoord n v ζ),
      (coe_restrictRootsOfUnity_ofAdicCompletion v _).trans
        (congrArg (ofAdicCompletion R K v) (coe_rootsOfUnityFiniteCoord v ζ))⟩)
  obtain rfl : ξ = ζ := Subtype.ext h
  exact hξ

section CommMonoid

variable {A : Type*} [CommMonoid A] [TopologicalSpace A] [ContinuousMul A] {n : ℕ}

/-- The product of local characters over the infinite places and a finite set `S` of finite
places. -/
private noncomputable def prodLocal (χ : ∀ w : InfinitePlace K, rootsOfUnity n w.Completion →ₜ* A)
    (ψ : ∀ v : HeightOneSpectrum R, rootsOfUnity n (v.adicCompletion K) →ₜ* A)
    (S : Finset (HeightOneSpectrum R)) : rootsOfUnity n 𝔸[R, K] →ₜ* A :=
  (∏ w, (χ w).comp (rootsOfUnityInfiniteCoord n w)) *
    ∏ v ∈ S, (ψ v).comp (rootsOfUnityFiniteCoord n v)

variable (χ : ∀ w : InfinitePlace K, rootsOfUnity n w.Completion →ₜ* A)
  (ψ : ∀ v : HeightOneSpectrum R, rootsOfUnity n (v.adicCompletion K) →ₜ* A)
  (S : Finset (HeightOneSpectrum R))

/-- The value of `prodLocal` is the product of the local values. -/
private theorem prodLocal_apply (ζ : rootsOfUnity n 𝔸[R, K]) : prodLocal χ ψ S ζ =
    (∏ w, χ w (rootsOfUnityInfiniteCoord n w ζ)) *
      ∏ v ∈ S, ψ v (rootsOfUnityFiniteCoord n v ζ) := by
  simp only [prodLocal, mul_apply, _root_.prod_apply, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]

/-- The restriction of `prodLocal` to an infinite place is the given local character. -/
private theorem prodLocal_ofCompletion (w : InfinitePlace K) (u : rootsOfUnity n w.Completion) :
    prodLocal χ ψ S (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = χ w u := by
  rw [prodLocal_apply]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_single_of_mem w (Finset.mem_univ w)
    fun w' _ h ↦ by
      rw [rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofCompletion_of_ne h, map_one])
    (Finset.prod_eq_one fun v _ ↦ by
      rw [rootsOfUnityFiniteCoord_restrictRootsOfUnity_ofCompletion, map_one])).trans ?_
  rw [rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofCompletion_self, mul_one]

/-- The restriction of `prodLocal` to a finite place is the given local character, if that
character is trivial outside `S`. -/
private theorem prodLocal_ofAdicCompletion {v : HeightOneSpectrum R}
    (hv : v ∉ S → ∀ u, ψ v u = 1) (u : rootsOfUnity n (v.adicCompletion K)) :
    prodLocal χ ψ S (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = ψ v u := by
  rw [prodLocal_apply]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun w _ ↦ by
      rw [rootsOfUnityInfiniteCoord_restrictRootsOfUnity_ofAdicCompletion, map_one])
    (Finset.prod_eq_single v (fun v' _ h ↦ by
      rw [rootsOfUnityFiniteCoord_restrictRootsOfUnity_ofAdicCompletion_of_ne h, map_one])
      fun h ↦ hv h _)).trans ?_
  rw [rootsOfUnityFiniteCoord_restrictRootsOfUnity_ofAdicCompletion_self, one_mul]

/-- **The character of `μ_n(𝔸_K)` with given local components.** Let `χ_w` and `ψ_v` be continuous
characters of the groups `μ_n(K_w)` and `μ_n(K_v)` for the infinite places `w` and the finite places
`v`, and let `ψ_v` be trivial for almost every `v`. The value at a torsion idele `ζ` is the product
of the values `χ_w(ζ_w)` and `ψ_v(ζ_v)` over all places. By
`NumberField.IdeleGroup.rootsOfUnity_continuousMonoidHom_ext`, the values at the ideles
that are concentrated at one place determine the character. -/
noncomputable def rootsOfUnityContinuousMonoidHomOfLocal (hψ : ∀ᶠ v in cofinite, ∀ u, ψ v u = 1) :
    rootsOfUnity n 𝔸[R, K] →ₜ* A :=
  prodLocal χ ψ (eventually_cofinite.1 hψ).toFinset

/-- The value of the character with given local components is the product of the local values over
the infinite places and over a finite set `S` of finite places outside which `ψ` is trivial. -/
theorem rootsOfUnityContinuousMonoidHomOfLocal_apply (hψ : ∀ᶠ v in cofinite, ∀ u, ψ v u = 1)
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v ∉ S, ∀ u, ψ v u = 1)
    (ζ : rootsOfUnity n 𝔸[R, K]) :
    rootsOfUnityContinuousMonoidHomOfLocal χ ψ hψ ζ =
      (∏ w, χ w (rootsOfUnityInfiniteCoord n w ζ)) *
        ∏ v ∈ S, ψ v (rootsOfUnityFiniteCoord n v ζ) := by
  classical
  have hT : ∀ v ∉ (eventually_cofinite.1 hψ).toFinset, ∀ u, ψ v u = 1 := fun v hv ↦ by
    simpa using hv
  refine (prodLocal_apply χ ψ _ ζ).trans (congrArg _ ?_)
  exact (Finset.prod_subset Finset.subset_union_left fun v _ hv ↦ hT v hv _).trans
    (Finset.prod_subset Finset.subset_union_right fun v _ hv ↦ hS v hv _).symm

/-- The character with given local components restricts to `χ_w` at an infinite place `w`. -/
@[simp]
theorem rootsOfUnityContinuousMonoidHomOfLocal_apply_ofCompletion
    (hψ : ∀ᶠ v in cofinite, ∀ u, ψ v u = 1) (w : InfinitePlace K)
    (u : rootsOfUnity n w.Completion) :
    rootsOfUnityContinuousMonoidHomOfLocal χ ψ hψ
      (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) = χ w u :=
  prodLocal_ofCompletion χ ψ _ w u

/-- The character with given local components restricts to `ψ_v` at a finite place `v`. -/
@[simp]
theorem rootsOfUnityContinuousMonoidHomOfLocal_apply_ofAdicCompletion
    (hψ : ∀ᶠ v in cofinite, ∀ u, ψ v u = 1) (v : HeightOneSpectrum R)
    (u : rootsOfUnity n (v.adicCompletion K)) :
    rootsOfUnityContinuousMonoidHomOfLocal χ ψ hψ
      (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = ψ v u :=
  prodLocal_ofAdicCompletion χ ψ _
    (fun hv ↦ not_not.1 fun h ↦ hv ((eventually_cofinite.1 hψ).mem_toFinset.2 h)) u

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
  refine ⟨rootsOfUnityContinuousMonoidHomOfLocal χ ψ hψ,
    ⟨rootsOfUnityContinuousMonoidHomOfLocal_apply_ofCompletion χ ψ hψ,
      rootsOfUnityContinuousMonoidHomOfLocal_apply_ofAdicCompletion χ ψ hψ⟩,
    fun ω' h ↦ rootsOfUnity_continuousMonoidHom_ext (fun w u ↦ ?_) fun v u ↦ ?_⟩
  · rw [h.1, rootsOfUnityContinuousMonoidHomOfLocal_apply_ofCompletion]
  · rw [h.2, rootsOfUnityContinuousMonoidHomOfLocal_apply_ofAdicCompletion]

/-- **The value of a character is the product of the local values.** Let `ω` be a continuous
character of `μ_n(𝔸_K)` that is trivial on `μ_n(K_v)` for the finite places `v` outside a finite set
`S`. Then its value at a torsion idele `ζ` is the product of its values at the local components of
`ζ` at the infinite places and the places in `S`. -/
theorem rootsOfUnity_continuousMonoidHom_apply (ω : rootsOfUnity n 𝔸[R, K] →ₜ* A)
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v ∉ S, ∀ u : rootsOfUnity n (v.adicCompletion K),
      ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) = 1)
    (ζ : rootsOfUnity n 𝔸[R, K]) :
    ω ζ =
      (∏ w : InfinitePlace K, ω (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n
        (rootsOfUnityInfiniteCoord n w ζ))) *
      ∏ v ∈ S, ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n
        (rootsOfUnityFiniteCoord n v ζ)) := by
  -- the restrictions of `ω` to the groups `μ_n(K_v)`
  let χ (w : InfinitePlace K) : rootsOfUnity n w.Completion →ₜ* A :=
    ω.comp (rootsOfUnityOfCompletion n w)
  let ψ (v : HeightOneSpectrum R) : rootsOfUnity n (v.adicCompletion K) →ₜ* A :=
    ω.comp (rootsOfUnityOfAdicCompletion n v)
  have hχ (w : InfinitePlace K) (u : rootsOfUnity n w.Completion) :
      χ w u = ω (restrictRootsOfUnity (AdeleRing.ofCompletion R K w) n u) := by
    simp only [χ, ContinuousMonoidHom.coe_comp, Function.comp_apply, coe_rootsOfUnityOfCompletion]
  have hψ (v : HeightOneSpectrum R) (u : rootsOfUnity n (v.adicCompletion K)) :
      ψ v u = ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion R K v) n u) := by
    simp only [ψ, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      coe_rootsOfUnityOfAdicCompletion]
  have hω : ω = prodLocal χ ψ S := rootsOfUnity_continuousMonoidHom_ext
    (fun w u ↦ by rw [prodLocal_ofCompletion, hχ])
    (fun v u ↦ by rw [prodLocal_ofAdicCompletion χ ψ S fun hv x ↦ (hψ v x).trans (hS v hv x), hψ])
  refine (DFunLike.congr_fun hω ζ).trans <| (prodLocal_apply χ ψ S ζ).trans ?_
  simp only [hχ, hψ]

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
  refine (rootsOfUnity_continuousMonoidHom_apply ω hS
    (restrictRootsOfUnity (algebraMap K 𝔸[R, K]) n x)).trans ?_
  simp only [rootsOfUnityInfiniteCoord_restrictRootsOfUnity_algebraMap,
    rootsOfUnityFiniteCoord_restrictRootsOfUnity_algebraMap]

end CommMonoid

end NumberField.IdeleGroup
