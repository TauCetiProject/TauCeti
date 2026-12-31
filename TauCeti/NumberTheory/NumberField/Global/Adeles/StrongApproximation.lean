/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Place.Basic
import TauCeti.NumberTheory.NumberField.Global.Approximation.Strong
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Strong approximation in the adele ring, omitting finite places

Let `K` be a number field and `S` a set of finite places of `K`. The adeles *supported on `S`*,
`𝔸_S`, are those vanishing at every infinite place and at every finite place outside `S`; they
form an ideal of the adele ring (`NumberField.AdeleRing.supported`).

The diagonal copy of `K` is discrete in the adele ring, so `K + 𝔸_∅ = K` is not dense. As soon as
`S` is nonempty, `K + 𝔸_S` is dense (`NumberField.AdeleRing.dense_range_algebraMap_add_supported`):
this is strong approximation for the additive group, with the infinite places kept and the
finite places of `S` left out. It follows from strong approximation away from one finite place
`v₀ ∈ S` (`NumberField.AdeleRing.exists_forall_algebraMap_mem_of_isOpen`): an element `x ∈ K` in
prescribed neighbourhoods of the components of a given adele at the places other than `v₀`, which
are the local integers at almost all of them, differs from the adele by an element of `𝔸_{v₀}` up to
a small error.

Because `𝔸_S` is an ideal, the matrices with entries in `𝔸_S` are stable under left multiplication
by every matrix over the adeles. So for every `x ∈ GL_n(𝔸)` and every index type `κ`, the set
`{x⁻¹ξ + u}`, with `ξ` a matrix over `K` and `u` a matrix over `𝔸_S`, is dense in the `n × κ`
matrices over the adeles
(`NumberField.AdeleRing.dense_range_inv_mul_map_algebraMap_add_supported`).

## Main definitions

* `NumberField.AdeleRing.supported`: the ideal `𝔸_S` of adeles supported on a set `S` of finite
  places.

## Main results

* `NumberField.AdeleRing.dense_range_algebraMap_add_supported`: `K + 𝔸_S` is dense in the adele
  ring for nonempty `S`.
* `NumberField.AdeleRing.exists_forall_algebraMap_mem_of_isOpen`: an element of `K` in prescribed
  open sets at all places but one finite place.
* `NumberField.AdeleRing.dense_range_inv_mul_map_algebraMap_add_supported`: the matrix form,
  after moving by `x⁻¹` for `x ∈ GL_n(𝔸)`.
* `NumberField.AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported`: the matrix form read
  on pairs `(c_∞, c_f)` of matrices over the infinite and the finite adeles, the pairs
  `(x_∞⁻¹ ξ, x_f⁻¹ ξ + u)` with `u` finite and supported on `S` (`e_S • u = u` for the idempotent
  `e_S = IsDedekindDomain.FiniteAdeleRing.indicatorOne S`) being dense.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §15.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. I,
  2nd ed., Lemma 5.7 (strong approximation for unipotent groups).
-/

public section

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField Pointwise

namespace NumberField.AdeleRing

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The adeles *supported on* a set `S` of finite places: those vanishing at every infinite place
and at every finite place outside `S`. They form an ideal `𝔸_S` of the adele ring. -/
def supported (S : Set (HeightOneSpectrum R)) : Ideal (AdeleRing R K) where
  carrier := {a | a.1 = 0 ∧ ∀ v ∉ S, a.2 v = 0}
  add_mem' {a b} ha hb := ⟨by rw [fst_add, ha.1, hb.1, add_zero], fun v hv ↦ by
    rw [snd_add, FiniteAdeleRing.add_apply, ha.2 v hv, hb.2 v hv, add_zero]⟩
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  smul_mem' c a ha := ⟨by rw [smul_eq_mul, fst_mul, ha.1, mul_zero], fun v hv ↦ by
    rw [smul_eq_mul, snd_mul, FiniteAdeleRing.mul_apply, ha.2 v hv, mul_zero]⟩

variable {R K}

/-- An adele is supported on `S` when it vanishes at every infinite place and at every finite
place outside `S`. -/
@[simp]
theorem mem_supported {S : Set (HeightOneSpectrum R)} {a : AdeleRing R K} :
    a ∈ supported R K S ↔ a.1 = 0 ∧ ∀ v ∉ S, a.2 v = 0 :=
  Iff.rfl

variable (R K) in
/-- The ideal of adeles supported on `S` grows with `S`. -/
theorem supported_mono : Monotone (supported R K) :=
  fun _ _ hST _ ha ↦ ⟨ha.1, fun v hv ↦ ha.2 v fun h ↦ hv (hST h)⟩

variable (R K) in
/-- Only `0` is supported on the empty set of places. -/
@[simp]
theorem supported_empty : supported R K ∅ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha ↦ Prod.ext ha.1 ?_
  exact FiniteAdeleRing.ext K fun v ↦ ha.2 v (Set.notMem_empty v)

/-- The adele that is `z` at the finite place `v` and `0` at every other place, infinite or
finite, is supported on every set of finite places containing `v`. -/
theorem single_mem_supported {S : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    (hv : v ∈ S) (z : v.adicCompletion K) :
    ((0, FiniteAdeleRing.single K v z) : AdeleRing R K) ∈ supported R K S :=
  ⟨rfl, fun _ hw ↦ FiniteAdeleRing.single_apply_of_ne (by rintro rfl; exact hw hv) z⟩

variable [NumberField K]

/-- **Strong approximation at all places but one.** Given nonempty open subsets of the completions
of `K` at the infinite places and at the finite places other than `v₀`, which are the local integers
at almost all finite places, there is an element of `K` lying in all of them. -/
theorem exists_forall_algebraMap_mem_of_isOpen (v₀ : HeightOneSpectrum (𝓞 K))
    (A : ∀ w : InfinitePlace K, Set w.Completion)
    (B : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K))
    (hA : ∀ w, IsOpen (A w)) (hA' : ∀ w, (A w).Nonempty)
    (hB : ∀ v ≠ v₀, IsOpen (B v)) (hB' : ∀ v ≠ v₀, (B v).Nonempty)
    (hBv : ∀ᶠ v in Filter.cofinite, B v = v.adicCompletionIntegers K) :
    ∃ t : K, (∀ w, algebraMap K w.Completion t ∈ A w) ∧
      ∀ v ≠ v₀, algebraMap K (v.adicCompletion K) t ∈ B v := by
  classical
  let S := (Filter.eventually_cofinite.1 hBv).toFinset.erase v₀
  obtain ⟨t, htB, htA, ht⟩ :=
    TauCeti.GlobalNumberFields.exists_forall_algebraMap_mem_and_forall_norm_le_one (.inl v₀) S
      Finset.univ (fun v hv ↦ Sum.inl_injective.ne (Finset.ne_of_mem_erase hv))
      (fun _ _ ↦ Sum.inr_ne_inl) B A
      (fun v hv ↦ ⟨hB v (Finset.ne_of_mem_erase hv), hB' v (Finset.ne_of_mem_erase hv)⟩)
      fun w _ ↦ ⟨hA w, hA' w⟩
  refine ⟨t, fun w ↦ htA w (Finset.mem_univ w), fun v hv ↦ ?_⟩
  by_cases hvS : v ∈ S
  · exact htB v hvS
  · have hBv : B v = v.adicCompletionIntegers K := by simpa [S, hv] using hvS
    rw [hBv, SetLike.mem_coe, ← FinitePlace.mk_apply_le_one_iff_algebraMap_mem,
      ← FinitePlace.norm_algebraMap_adicCompletion]
    exact ht v hvS (Sum.inl_injective.ne hv)

/-- **Strong approximation omitting finite places.** For a nonempty set `S` of finite places of a
number field `K`, the sum `K + 𝔸_S` of the diagonal copy of `K` and the adeles supported on `S` is
dense in the adele ring.

Some place must be left out: for `S = ∅` the sum is the diagonal copy of `K`, which is
discrete. -/
theorem dense_range_algebraMap_add_supported {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Nonempty) :
    Dense (Set.range (algebraMap K (AdeleRing (𝓞 K) K)) +
      (supported (𝓞 K) K S : Set (AdeleRing (𝓞 K) K))) := by
  obtain ⟨v₀, hv₀⟩ := hS
  refine fun a ↦ mem_closure_iff_nhds.2 fun W hW ↦ ?_
  obtain ⟨A, B, hA, hB, hBv, hAB⟩ := exists_box_subset_of_mem_nhds hW
  obtain ⟨t, htA, htB⟩ := exists_forall_algebraMap_mem_of_isOpen v₀ (fun w ↦ interior (A w))
    (fun v ↦ interior (B v)) (fun _ ↦ isOpen_interior)
    (fun w ↦ ⟨_, mem_interior_iff_mem_nhds.2 (hA w)⟩) (fun _ _ ↦ isOpen_interior)
    (fun v _ ↦ ⟨_, mem_interior_iff_mem_nhds.2 (hB v)⟩) <| hBv.mono fun v hv ↦ by
      rw [hv]
      exact (Valued.isOpen_valuationSubring _).interior_eq
  -- the adele that is `a v₀` at `v₀` and `t` at every other place lies in the box
  refine ⟨_, hAB (algebraMap K _ t + single K v₀ (a.2 v₀ - algebraMap K _ t)) (fun w ↦ ?_)
    fun v ↦ ?_, _, ⟨t, rfl⟩, _, single_mem_supported hv₀ _, by rw [single_apply]⟩
  · have h (z : v₀.adicCompletion K) : infiniteProj K w (single K v₀ z) = 0 := by simp
    rw [← infiniteProj_apply, map_add, AlgHomClass.commutes, h, add_zero]
    exact interior_subset (htA w)
  · rw [← proj_apply, map_add, AlgHomClass.commutes]
    obtain rfl | hv := eq_or_ne v v₀
    · rw [proj_single, add_sub_cancel]
      exact mem_of_mem_nhds (hB v)
    · rw [proj_apply, single_apply, FiniteAdeleRing.single_apply_of_ne hv, add_zero]
      exact interior_subset (htB v hv)

/-- **Strong approximation omitting finite places, for matrices.** For a nonempty set `S` of finite
places of a number field `K` and `x ∈ GL_ι(𝔸)`, the matrices `x⁻¹ξ + u`, with `ξ` an `ι × κ` matrix
over `K` and `u` an `ι × κ` matrix with entries in `𝔸_S`, are dense in the `ι × κ` matrices over
the adeles. -/
theorem dense_range_inv_mul_map_algebraMap_add_supported {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Nonempty) (x : GL ι (AdeleRing (𝓞 K) K)) :
    Dense (Set.range (fun ξ : Matrix ι κ K ↦
        (↑x⁻¹ : Matrix ι ι (AdeleRing (𝓞 K) K)) * ξ.map (algebraMap K (AdeleRing (𝓞 K) K))) +
      {u : Matrix ι κ (AdeleRing (𝓞 K) K) | ∀ i j, u i j ∈ supported (𝓞 K) K S}) := by
  -- Entrywise, `K + 𝔸_S` is dense, so the matrices `ξ + u` are dense; left multiplication by
  -- `x⁻¹` is a continuous surjection that keeps `u` with entries in the ideal `𝔸_S`.
  set D : Set (Matrix ι κ (AdeleRing (𝓞 K) K)) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      Set.range (algebraMap K (AdeleRing (𝓞 K) K)) +
        (supported (𝓞 K) K S : Set (AdeleRing (𝓞 K) K))
  have hD : Dense D :=
    dense_pi _ fun _ _ ↦ dense_pi _ fun _ _ ↦ dense_range_algebraMap_add_supported hS
  have hsurj : Function.Surjective
      fun M : Matrix ι κ (AdeleRing (𝓞 K) K) ↦ (↑x⁻¹ : Matrix ι ι (AdeleRing (𝓞 K) K)) * M :=
    fun M ↦ ⟨(↑x : Matrix ι ι _) * M, by simp [← Matrix.mul_assoc]⟩
  refine (hsurj.denseRange.dense_image (continuous_const.matrix_mul continuous_id) hD).mono ?_
  rintro _ ⟨M, hM, rfl⟩
  choose y hy u hu huM using fun i j ↦ Set.mem_add.1 (hM i (Set.mem_univ i) j (Set.mem_univ j))
  choose ξ hξ using hy
  refine ⟨_, ⟨Matrix.of fun i j ↦ ξ i j, rfl⟩, (↑x⁻¹ : Matrix ι ι _) * Matrix.of fun i j ↦ u i j,
    fun i j ↦ ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hu k j)
  · dsimp only
    rw [← Matrix.mul_add]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, hξ, huM]

open Matrix in
/-- **Strong approximation omitting finite places, in archimedean and finite components.** For a
nonempty set `S` of finite places and `x = (x_∞, x_f)`, the pairs `(x_∞⁻¹ ξ, x_f⁻¹ ξ + u)`, with
`ξ` a matrix over `K` and `u` a matrix over the finite adeles supported on `S`, are dense in the
pairs of matrices over the infinite and the finite adeles. -/
theorem dense_prod_inv_mul_map_algebraMap_add_supported {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Nonempty)
    (x : GL ι (InfiniteAdeleRing K) × GL ι 𝔸ᶠ[K]) :
    Dense {c : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K] | ∃ (ξ : Matrix ι κ K)
      (u : Matrix ι κ 𝔸ᶠ[K]), FiniteAdeleRing.indicatorOne (K := K) S • u = u ∧
        c = ((x.1 : Matrix ι ι _)⁻¹ * ξ.map (algebraMap K _),
          (x.2 : Matrix ι ι _)⁻¹ * ξ.map (algebraMap K _) + u)} := by
  let h := Matrix.prodHomeomorph ι κ (InfiniteAdeleRing K) 𝔸ᶠ[K]
  let Φ (M : Matrix ι κ 𝔸[K]) : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K] :=
    ((x.1 : Matrix ι ι _)⁻¹ * (h M).1, (x.2 : Matrix ι ι _)⁻¹ * (h M).2)
  have hΦ : Continuous Φ :=
    (continuous_const.matrix_mul (continuous_fst.comp h.continuous)).prodMk
      (continuous_const.matrix_mul (continuous_snd.comp h.continuous))
  have hsurj : Function.Surjective Φ := fun c ↦ by
    refine ⟨h.symm ((x.1 : Matrix ι ι _) * c.1, (x.2 : Matrix ι ι _) * c.2), ?_⟩
    simp only [Φ, Homeomorph.apply_symm_apply, ← Matrix.mul_assoc, ← coe_units_inv,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  -- Transport the dense set of `dense_range_inv_mul_map_algebraMap_add_supported` for `x = 1`
  -- by `Φ`; the finite component of an adele supported on `S` is supported on `S`.
  refine (hsurj.denseRange.dense_image hΦ
    (dense_range_inv_mul_map_algebraMap_add_supported (κ := κ) hS 1)).mono ?_
  rintro _ ⟨_, ⟨_, ⟨ξ, rfl⟩, u, hu, rfl⟩, rfl⟩
  refine ⟨ξ, (x.2 : Matrix ι ι _)⁻¹ * (h u).2, ?_, ?_⟩
  · rw [← Matrix.mul_smul]
    congr 1
    refine Matrix.ext fun i k ↦ FiniteAdeleRing.ext (R := 𝓞 K) K fun v ↦ ?_
    by_cases hv : v ∈ S
    · simp [h, FiniteAdeleRing.indicatorOne_apply_of_mem hv]
    · simp [h, FiniteAdeleRing.indicatorOne_apply_of_notMem hv,
        (mem_supported.mp (hu i k)).2 v hv]
  · simp only [Φ, inv_one, Units.val_one, Matrix.one_mul, ← Matrix.mul_add]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> ext i k
    · simp [h, (mem_supported.mp (hu i k)).1]
    · simp [h]

end NumberField.AdeleRing
