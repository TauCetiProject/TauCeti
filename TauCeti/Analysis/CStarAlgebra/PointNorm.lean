/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Topology.Algebra.PointwiseTopology.StarAlgHom
public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The point-norm topology on C⋆-algebra homomorphisms

With `open scoped TauCeti.PointwiseTopology`, convergence of star homomorphisms means norm
convergence at each element. Contractivity makes evaluation jointly continuous, so two
varying maps can be composed continuously. It also upgrades pointwise convergence to locally
uniform convergence, in particular uniform convergence on every compact set.

Evaluation on any family generating the source as a C⋆-algebra identifies the homomorphism
space with a closed subspace of the corresponding product of copies of the target. This
allows point-norm neighborhoods to be tested on finitely many generators. A countable dense
family therefore gives complete metrizability for a separable source and a Polish space
when both algebras are separable.

The closed embedding is the C⋆-algebra analogue of
`TauCeti.PointwiseTopology.isClosedEmbedding_eval_generators` for groups. Here a limit on
generators must extend across the norm closure as well as the algebraic operations.
-/

public section

open Topology Filter TopologicalSpace
open scoped TauCeti.PointwiseTopology

namespace NonUnitalStarAlgHom

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Evaluation in the point-norm topology is jointly continuous, even for nonunital maps. -/
instance : ContinuousEval (A →⋆ₙₐ[ℂ] B) A B where
  continuous_eval := continuous_iff_continuousAt.mpr fun p ↦
    tendsto_apply_of_tendsto (g := p.1) (f := Prod.fst)
      (fun a ↦ (continuous_fst.eval_const a).tendsto p) (continuous_snd.tendsto p)

/-- Composition of two varying star homomorphisms is point-norm continuous. -/
@[fun_prop]
theorem continuous_comp {A : Type*} [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A]
    [Star A] :
    Continuous fun p : (B →⋆ₙₐ[ℂ] C) × (A →⋆ₙₐ[ℂ] B) ↦ p.1.comp p.2 := by
  refine continuous_iff.mpr fun a ↦ ?_
  simp only [comp_apply]
  exact continuous_fst.eval (continuous_snd.eval_const a)

/-- A net converges in point-norm exactly when it converges locally uniformly. -/
theorem tendsto_iff_tendstoLocallyUniformly {ι : Type*} {l : Filter ι}
    {f : ι → A →⋆ₙₐ[ℂ] B} {φ : A →⋆ₙₐ[ℂ] B} :
    Tendsto f l (𝓝 φ) ↔ TendstoLocallyUniformly (fun i ↦ ⇑(f i)) φ l := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_iff_forall_tendsto.mpr h.tendsto_at⟩
  exact TauCeti.tendstoLocallyUniformly_of_forall_continuousAt
    (Φ := fun a (ψ : A →⋆ₙₐ[ℂ] B) ↦ ψ a) (fun _ ↦
      (continuous_snd.eval continuous_fst).continuousAt) h

/-- A net of homomorphisms that is pointwise Cauchy on generators has a point-norm limit.
No limit homomorphism or relations on the candidate generator values need be supplied. -/
theorem exists_tendsto_of_cauchy_on_generators {ι : Type*} {l : Filter ι}
    {f : ι → A →⋆ₙₐ[ℂ] B} {s : Set A} (hs : Dense (NonUnitalStarAlgebra.adjoin ℂ s : Set A))
    (hf : ∀ a ∈ s, Cauchy (map (fun i ↦ f i a) l)) :
    ∃ φ, Tendsto f l (𝓝 φ) := by
  obtain ⟨φ, hφ⟩ := exists_forall_tendsto_of_cauchy_on_generators hs hf
  exact ⟨φ, tendsto_iff_forall_tendsto.mpr hφ⟩

/-- Evaluation at a generating family is a closed embedding for the point-norm topology. -/
theorem isClosedEmbedding_eval_generators {ι : Type*} {s : ι → A}
    (hs : Dense (NonUnitalStarAlgebra.adjoin ℂ (Set.range s) : Set A)) :
    IsClosedEmbedding fun φ : A →⋆ₙₐ[ℂ] B ↦ φ ∘ s := by
  let E (φ : A →⋆ₙₐ[ℂ] B) := φ ∘ s
  have hE : Continuous E := continuous_pi fun i ↦ continuous_eval_const (s i)
  refine ⟨IsInducing.isEmbedding (isInducing_iff_nhds.mpr fun φ ↦
    le_antisymm (hE.tendsto φ).le_comap ?_), isClosed_iff_frequently.mpr fun g hg ↦ ?_⟩
  · have h : Tendsto E (comap E (𝓝 (E φ))) (𝓝 (E φ)) := tendsto_comap
    refine tendsto_id'.mp (tendsto_iff_forall_tendsto.mpr (tendsto_of_dense_adjoin hs ?_))
    rintro _ ⟨i, rfl⟩
    exact tendsto_pi_nhds.mp h i
  · -- Pull the neighborhood filter back to homomorphisms realizing the approximations.
    have : (comap E (𝓝 g)).NeBot := comap_neBot_iff_frequently.mpr hg
    have h : Tendsto E (comap E (𝓝 g)) (𝓝 g) := tendsto_comap
    obtain ⟨φ, hφ⟩ := exists_tendsto_of_cauchy_on_generators (f := id)
      (l := comap E (𝓝 g)) hs (by
        rintro _ ⟨i, rfl⟩
        exact (tendsto_pi_nhds.mp h i).cauchy_map)
    exact ⟨φ, tendsto_nhds_unique ((hE.tendsto φ).comp hφ) h⟩

/-- A point-norm neighborhood basis uses a single tolerance on finitely many generators. -/
theorem hasBasis_nhds_of_dense_adjoin {ι : Type*} {s : ι → A}
    (φ : A →⋆ₙₐ[ℂ] B) (hs : Dense (NonUnitalStarAlgebra.adjoin ℂ (Set.range s) : Set A)) :
    (𝓝 φ).HasBasis (fun p : Finset ι × ℝ ↦ 0 < p.2)
      (fun p ↦ {ψ | ∀ i ∈ p.1, ‖ψ (s i) - φ (s i)‖ < p.2}) := by
  rw [(isClosedEmbedding_eval_generators hs).isInducing.nhds_eq_comap φ, nhds_pi]
  have hb := hasBasis_pi_same_index (fun i ↦ Metric.nhds_basis_ball (x := φ (s i)))
    (fun I r hI hr ↦ by
      have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ I, δ < r i :=
        hI.eventually_all.mpr fun i hi ↦ eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (hr i hi))
      obtain ⟨δ, hδ, hd⟩ := (eventually_mem_nhdsWithin.and h).exists
      exact ⟨δ, hδ, fun i hi ↦ Metric.ball_subset_ball (hd i hi).le⟩)
  refine (hb.comap (fun ψ : A →⋆ₙₐ[ℂ] B ↦ ψ ∘ s)).to_hasBasis ?_ ?_
  · rintro ⟨t, ε⟩ ⟨ht, hε⟩
    refine ⟨⟨ht.toFinset, ε⟩, hε, ?_⟩
    simp [Set.subset_def, Set.mem_pi, dist_eq_norm]
  · rintro ⟨t, ε⟩ hε
    refine ⟨⟨t, ε⟩, ⟨t.finite_toSet, hε⟩, ?_⟩
    simp [Set.subset_def, Set.mem_pi, dist_eq_norm]

section Separable

variable [SeparableSpace A]

/-- A separable source gives a completely metrizable point-norm topology. -/
instance : IsCompletelyMetrizableSpace (A →⋆ₙₐ[ℂ] B) :=
  IsClosedEmbedding.IsCompletelyMetrizableSpace <| isClosedEmbedding_eval_generators
    (Dense.mono (NonUnitalStarAlgebra.subset_adjoin ℂ _) (denseRange_denseSeq A))

/-- The point-norm space of homomorphisms between separable C⋆-algebras is Polish. -/
instance [SeparableSpace B] : PolishSpace (A →⋆ₙₐ[ℂ] B) :=
  (isClosedEmbedding_eval_generators (B := B)
    (Dense.mono (NonUnitalStarAlgebra.subset_adjoin ℂ _) (denseRange_denseSeq A))).polishSpace

end Separable

end NonUnitalStarAlgHom

namespace StarAlgHom

variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- Evaluation of unital star homomorphisms is jointly continuous in point-norm. -/
instance : ContinuousEval (A →⋆ₐ[ℂ] B) A B :=
  .of_continuous_forget continuous_toNonUnitalStarAlgHom coe_toNonUnitalStarAlgHom

/-- Composition of unital star homomorphisms is jointly point-norm continuous. -/
@[fun_prop]
theorem continuous_comp {A : Type*} [Semiring A] [Algebra ℂ A] [Star A] :
    Continuous fun p : (B →⋆ₐ[ℂ] C) × (A →⋆ₐ[ℂ] B) ↦ p.1.comp p.2 := by
  refine continuous_iff.mpr fun a ↦ ?_
  simp only [comp_apply]
  exact continuous_fst.eval (continuous_snd.eval_const a)

/-- Point-norm convergence of unital homomorphisms is locally uniform convergence. -/
theorem tendsto_iff_tendstoLocallyUniformly {ι : Type*} {l : Filter ι}
    {f : ι → A →⋆ₐ[ℂ] B} {φ : A →⋆ₐ[ℂ] B} :
    Tendsto f l (𝓝 φ) ↔ TendstoLocallyUniformly (fun i ↦ ⇑(f i)) φ l := by
  rw [isClosedEmbedding_toNonUnitalStarAlgHom.tendsto_nhds_iff,
    NonUnitalStarAlgHom.tendsto_iff_tendstoLocallyUniformly]
  simp only [Function.comp_apply, coe_toNonUnitalStarAlgHom]

/-- A net of unital homomorphisms that is Cauchy on unital generators has a unital limit.
The nontrivial filter ensures that the limit lies in the closed subspace of unital maps. -/
theorem exists_tendsto_of_cauchy_on_generators {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → A →⋆ₐ[ℂ] B} {s : Set A} (hs : Dense (StarAlgebra.adjoin ℂ s : Set A))
    (hf : ∀ a ∈ s, Cauchy (map (fun i ↦ f i a) l)) :
    ∃ φ, Tendsto f l (𝓝 φ) := by
  have hc (a : A) (ha : a ∈ insert 1 s) :
      Cauchy (map (fun i ↦ (f i).toNonUnitalStarAlgHom a) l) := by
    simp only [coe_toNonUnitalStarAlgHom]
    rcases ha with rfl | ha
    · simp only [map_one]
      exact tendsto_const_nhds.cauchy_map
    · exact hf a ha
  have hd : Dense (NonUnitalStarAlgebra.adjoin ℂ (insert 1 s) : Set A) := by
    rw [NonUnitalStarAlgebra.adjoin_insert_one]
    exact hs
  obtain ⟨ψ, hψ⟩ := NonUnitalStarAlgHom.exists_tendsto_of_cauchy_on_generators
    (f := fun i ↦ (f i).toNonUnitalStarAlgHom) (l := l) hd hc
  obtain ⟨φ, rfl⟩ := isClosedEmbedding_toNonUnitalStarAlgHom.isClosed_range.mem_of_tendsto
    hψ (.of_forall fun i ↦ Set.mem_range_self (f i))
  exact ⟨φ, isClosedEmbedding_toNonUnitalStarAlgHom.tendsto_nhds_iff.mpr hψ⟩

/-- Evaluation on a unital generating family is a closed embedding in point-norm. -/
theorem isClosedEmbedding_eval_generators {ι : Type*} {s : ι → A}
    (hs : Dense (StarAlgebra.adjoin ℂ (Set.range s) : Set A)) :
    IsClosedEmbedding fun φ : A →⋆ₐ[ℂ] B ↦ φ ∘ s := by
  -- The extra coordinate for the unit is constant and can be dropped.
  let extend (g : ι → B) (i : Option ι) := i.elim 1 g
  have he : IsEmbedding extend := by
    refine .of_leftInverse (f := fun g i ↦ g (some i)) (fun _ ↦ rfl)
      (continuous_pi fun i ↦ continuous_apply (some i)) (continuous_pi ?_)
    rintro (_ | i)
    · exact continuous_const
    · exact continuous_apply i
  have hd : Dense (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range fun i : Option ι ↦ i.elim 1 s) : Set A) := by
    rw [Option.range_elim, NonUnitalStarAlgebra.adjoin_insert_one]
    exact hs
  refine .of_comp he ?_
  have h := (NonUnitalStarAlgHom.isClosedEmbedding_eval_generators (B := B) hd).comp
    isClosedEmbedding_toNonUnitalStarAlgHom
  convert h using 1
  funext φ i
  cases i <;> simp [extend]

/-- Point-norm neighborhoods of a unital map can be tested on finitely many unital generators. -/
theorem hasBasis_nhds_of_dense_adjoin {ι : Type*} {s : ι → A}
    (φ : A →⋆ₐ[ℂ] B) (hs : Dense (StarAlgebra.adjoin ℂ (Set.range s) : Set A)) :
    (𝓝 φ).HasBasis (fun p : Finset ι × ℝ ↦ 0 < p.2)
      (fun p ↦ {ψ | ∀ i ∈ p.1, ‖ψ (s i) - φ (s i)‖ < p.2}) := by
  have hd : Dense (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range fun i : Option ι ↦ i.elim 1 s) : Set A) := by
    rw [Option.range_elim, NonUnitalStarAlgebra.adjoin_insert_one]
    exact hs
  rw [isClosedEmbedding_toNonUnitalStarAlgHom.isInducing.nhds_eq_comap φ]
  have hb := NonUnitalStarAlgHom.hasBasis_nhds_of_dense_adjoin φ.toNonUnitalStarAlgHom hd
  refine (hb.comap toNonUnitalStarAlgHom).to_hasBasis ?_ ?_
  · rintro ⟨t, ε⟩ hε
    refine ⟨⟨t.eraseNone, ε⟩, hε, ?_⟩
    simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, coe_toNonUnitalStarAlgHom]
    rintro ψ h (_ | i) hi
    · simpa using hε
    · exact h i (Finset.mem_eraseNone.mpr hi)
  · rintro ⟨t, ε⟩ hε
    refine ⟨⟨t.insertNone, ε⟩, hε, ?_⟩
    simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, coe_toNonUnitalStarAlgHom]
    exact fun ψ h i hi ↦ h (some i) (Finset.some_mem_insertNone.mpr hi)

instance [SeparableSpace A] : IsCompletelyMetrizableSpace (A →⋆ₐ[ℂ] B) :=
  isClosedEmbedding_toNonUnitalStarAlgHom.IsCompletelyMetrizableSpace

instance [SeparableSpace A] [SeparableSpace B] : PolishSpace (A →⋆ₐ[ℂ] B) :=
  isClosedEmbedding_toNonUnitalStarAlgHom.polishSpace

end StarAlgHom
