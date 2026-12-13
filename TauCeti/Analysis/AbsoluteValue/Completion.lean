/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.UniformSpace.AbsoluteValue
public import TauCeti.Analysis.Normed.Field.WithAbs

/-!
# Completions at equivalent absolute values and weak approximation

Equivalent real absolute values on a field give the same uniform structure, even though the
norms on their completions can differ. We relate Mathlib's `AbsoluteValue.uniformSpace` on the
field itself to the normed field structure and to the embedding into the completion.
The comparison `AbsoluteValue.IsEquiv.completionEquiv` identifies the two completions as
topological algebras over the field. Its uniqueness lets us compare different choices of
representative for a place. The uniformity comparison uses
`AbsoluteValue.IsEquiv.isEmbedding_equivWithAbs`. For the converse we use the powers
criterion as in Mathlib's `AbsoluteValue.isEquiv_iff_isHomeomorph`.

For pairwise inequivalent absolute values, `AbsoluteValue.exists_forall_apply_sub_lt`
gives the ε-form of Mathlib's `AbsoluteValue.denseRange_algebraMap_pi` for indexed targets.
-/

public section

open Filter Topology

namespace AbsoluteValue

/-- The uniform structure given by a real absolute value agrees with the metric uniform
structure from its normed ring. -/
theorem uniformSpace_eq_toNormedRing {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ) :
    v.uniformSpace = (letI := v.toNormedRing; inferInstance : UniformSpace R) := by
  let := v.toNormedRing
  ext s
  rw [v.hasBasis_uniformity.mem_iff, Metric.uniformity_basis_dist.mem_iff]
  have hn : ∀ x : R, ‖x‖ = v x := fun _ ↦ rfl
  simp only [dist_eq_norm, hn, v.map_sub]

/-- An additive map into a normed group realizing the absolute value induces its uniformity. -/
theorem isUniformEmbedding_of_norm_eq {R E F : Type*} [CommRing R] [SeminormedAddGroup E]
    [FunLike F R E] [AddMonoidHomClass F R E] {v : AbsoluteValue R ℝ} (f : F)
    (hf : ∀ x, ‖f x‖ = v x) :
    letI := v.uniformSpace
    IsUniformEmbedding f := by
  rw [v.uniformSpace_eq_toNormedRing]
  let := v.toNormedRing
  exact (AddMonoidHomClass.isometry_of_norm f hf).isUniformEmbedding

/-- A real absolute value is continuous for its own uniform structure. -/
theorem continuous_uniformSpace {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ) :
    letI := v.uniformSpace
    Continuous v := by
  rw [v.uniformSpace_eq_toNormedRing]
  let := v.toNormedRing
  exact continuous_norm

variable {K : Type*} [Field K] {v w u : AbsoluteValue K ℝ}

/-- The topology from a real absolute value makes the field a topological field. -/
instance (v : AbsoluteValue K ℝ) : letI := v.uniformSpace
    IsTopologicalDivisionRing K := by
  rw [v.uniformSpace_eq_toNormedRing]
  let := v.toNormedField
  infer_instance

/-- The algebra map from a field with its absolute value uniformity to its completion
is a uniform embedding. -/
theorem Completion.isUniformEmbedding_algebraMap (v : AbsoluteValue K ℝ) :
    letI := v.uniformSpace
    IsUniformEmbedding (algebraMap K v.Completion) :=
  isUniformEmbedding_of_norm_eq _ (Completion.norm_algebraMap v)

/-- Equivalent absolute values induce the same uniform structure on the field. -/
theorem IsEquiv.uniformSpace_eq (h : v.IsEquiv w) : v.uniformSpace = w.uniformSpace := by
  let f := (WithAbs.equiv v).symm.toRingHom
  have hf : ∀ x, ‖f x‖ = v x := WithAbs.norm_toAbs_eq v
  have hg : ∀ x, ‖(WithAbs.congr v w (.refl K)).toRingHom.comp f x‖ = w x := by
    simp [f, WithAbs.norm_toAbs_eq]
  let := v.uniformSpace
  have he : IsUniformEmbedding (WithAbs.congr v w (.refl K)) :=
    AddMonoidHom.isUniformEmbedding_of_isEmbedding h.isEmbedding_equivWithAbs
  have hf' := (he.comp (isUniformEmbedding_of_norm_eq f hf)).isUniformInducing
  apply hf'.comap_uniformSpace.symm.trans
  let := w.uniformSpace
  exact (isUniformEmbedding_of_norm_eq _ hg).isUniformInducing.comap_uniformSpace

/-- The open unit ball consists of the elements whose powers tend to zero. -/
theorem tendsto_pow_atTop_nhds_zero_iff {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ) (x : R) :
    letI := v.uniformSpace
    Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0) ↔ v x < 1 := by
  rw [v.uniformSpace_eq_toNormedRing]
  let := v.toNormedRing
  have : NormMulClass R := ⟨v.map_mul⟩
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one

/-- Two real absolute values on a field are equivalent exactly when they induce the
same topology on the field. -/
theorem isEquiv_iff_toTopologicalSpace_eq :
    v.IsEquiv w ↔ v.uniformSpace.toTopologicalSpace = w.uniformSpace.toTopologicalSpace := by
  refine ⟨fun h ↦ congrArg (@UniformSpace.toTopologicalSpace K) h.uniformSpace_eq, fun h ↦ ?_⟩
  refine isEquiv_iff_lt_one_iff.2 fun x ↦ ?_
  rw [← v.tendsto_pow_atTop_nhds_zero_iff, ← w.tendsto_pow_atTop_nhds_zero_iff, h]

/-- Two real absolute values on a field are equivalent exactly when they induce the
same uniform structure. -/
theorem isEquiv_iff_uniformSpace_eq : v.IsEquiv w ↔ v.uniformSpace = w.uniformSpace :=
  ⟨IsEquiv.uniformSpace_eq, fun h ↦
    isEquiv_iff_toTopologicalSpace_eq.2 (congrArg (@UniformSpace.toTopologicalSpace K) h)⟩

namespace IsEquiv

open Completion

/-- The canonical topological `K`-algebra isomorphism between the completions at equivalent
absolute values. It fixes the image of `K` by `AlgHomClass.commutes`. -/
noncomputable def completionEquiv (h : v.IsEquiv w) : v.Completion ≃A[K] w.Completion := by
  let source : UniformSpace K := v.uniformSpace
  have hv := (isUniformEmbedding_algebraMap v).isUniformInducing
  have hw : IsUniformInducing (algebraMap K w.Completion) := by
    unfold source
    rw [h.uniformSpace_eq]
    let := w.uniformSpace
    exact (isUniformEmbedding_algebraMap w).isUniformInducing
  let f := IsDenseInducing.extendRingHom hv (denseRange_algebraMap v) hw.uniformContinuous
  let g := IsDenseInducing.extendRingHom hw (denseRange_algebraMap w) hv.uniformContinuous
  have hf : Continuous f := IsDenseInducing.continuous_extendRingHom ..
  have hg : Continuous g := IsDenseInducing.continuous_extendRingHom ..
  have hfK : ∀ x, f (algebraMap K v.Completion x) = algebraMap K w.Completion x :=
    fun _ ↦ IsDenseInducing.extendRingHom_eq ..
  have hgK : ∀ x, g (algebraMap K w.Completion x) = algebraMap K v.Completion x :=
    fun _ ↦ IsDenseInducing.extendRingHom_eq ..
  exact
    { toFun := f
      invFun := g
      map_mul' := map_mul f
      map_add' := map_add f
      map_smul' := fun c x ↦ by simp only [Algebra.smul_def, map_mul, hfK]
      continuous_toFun := hf
      continuous_invFun := hg
      left_inv := fun x ↦ congrFun ((denseRange_algebraMap v).equalizer (hg.comp hf)
        continuous_id (by ext a; simp [hfK, hgK])) x
      right_inv := fun x ↦ congrFun ((denseRange_algebraMap w).equalizer (hf.comp hg)
        continuous_id (by ext a; simp [hfK, hgK])) x }

/-- Any continuous function between these completions fixing the image of `K` is the
canonical comparison. -/
theorem eq_completionEquiv (h : v.IsEquiv w) {f : v.Completion → w.Completion}
    (hf : Continuous f) (hK : ∀ x, f (algebraMap K v.Completion x) = algebraMap K w.Completion x) :
    f = h.completionEquiv :=
  (denseRange_algebraMap v).equalizer hf h.completionEquiv.continuous
    (funext fun x ↦ (hK x).trans (h.completionEquiv.commutes x).symm)

@[simp]
theorem completionEquiv_refl (v : AbsoluteValue K ℝ) :
    (IsEquiv.refl v).completionEquiv = ContinuousAlgEquiv.refl K v.Completion :=
  DFunLike.ext' ((IsEquiv.refl v).eq_completionEquiv continuous_id fun _ ↦ Eq.refl _).symm

@[simp]
theorem completionEquiv_symm (h : v.IsEquiv w) :
    h.completionEquiv.symm = h.symm.completionEquiv :=
  DFunLike.ext' (h.symm.eq_completionEquiv h.completionEquiv.symm.continuous
    h.completionEquiv.symm.commutes)

@[simp]
theorem completionEquiv_trans (h : v.IsEquiv w) (h' : w.IsEquiv u) :
    h.completionEquiv.trans h'.completionEquiv = (h.trans h').completionEquiv :=
  DFunLike.ext' ((h.trans h').eq_completionEquiv
    (h.completionEquiv.trans h'.completionEquiv).continuous
    (h.completionEquiv.trans h'.completionEquiv).commutes)

/-- An absolute value equivalent to `v` extends uniquely to an absolute value on
`v.Completion` inducing its given uniform structure. -/
theorem existsUnique_extension (h : v.IsEquiv w) :
    ∃! b : AbsoluteValue v.Completion ℝ,
      b.uniformSpace = (inferInstance : UniformSpace v.Completion) ∧
      ∀ x : K, b (algebraMap K v.Completion x) = w x := by
  let e := h.completionEquiv
  let f := e.toAlgEquiv.toRingEquiv.toRingHom
  let a := (NormedField.toAbsoluteValue w.Completion).comp f.injective
  have ha : ∀ x, a x = ‖e x‖ := by
    simp [a, AbsoluteValue.comp_apply, f]
  have hK : ∀ x, a (algebraMap K v.Completion x) = w x := by
    intro x
    rw [ha, AlgHomClass.commutes, Completion.norm_algebraMap]
  refine ⟨a, ⟨?_, hK⟩, ?_⟩
  · have he := e.isUniformEmbedding.isUniformInducing.comap_uniformSpace
    let := a.uniformSpace
    exact (isUniformEmbedding_of_norm_eq e (fun x ↦ (ha x).symm)).isUniformInducing
      |>.comap_uniformSpace.symm.trans he
  · rintro b ⟨hb, hbK⟩
    have hc := b.continuous_uniformSpace
    rw [hb] at hc
    have hd : Continuous a := by
      rw [funext ha]
      exact e.continuous.norm
    exact DFunLike.ext' ((denseRange_algebraMap v).equalizer hc hd
      (funext fun x ↦ (hbK x).trans (hK x).symm))

end IsEquiv

/-- **Weak approximation.** A single field element approximates arbitrary targets for a finite
family of pairwise inequivalent nontrivial absolute values. -/
theorem exists_forall_apply_sub_lt {ι : Type*} [Finite ι] {a : ι → AbsoluteValue K ℝ}
    (ha : ∀ i, (a i).IsNontrivial) (hne : Pairwise fun i j ↦ ¬ (a i).IsEquiv (a j))
    (z : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ i, a i (x - z i) < ε := by
  let := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := (denseRange_algebraMap_pi ha hne).exists_dist_lt
    (fun i ↦ algebraMap K (WithAbs (a i)) (z i)) hε
  refine ⟨x, fun i ↦ ?_⟩
  have hi := (dist_pi_lt_iff hε).mp hx i
  rwa [dist_comm, dist_eq_norm, Pi.algebraMap_apply, ← map_sub, WithAbs.algebraMap_right_apply,
    Algebra.algebraMap_self_apply, WithAbs.norm_toAbs_eq] at hi

end AbsoluteValue
