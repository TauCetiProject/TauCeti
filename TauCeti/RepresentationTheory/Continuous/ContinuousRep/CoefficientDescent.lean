/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.BaireDescent
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom
public import TauCeti.Topology.Algebra.IntermediateField

import TauCeti.Data.Matrix.Mul
import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Descend.Topology

/-!
# Descent of representations and their morphisms to a finite coefficient field

Let `Γ` be a group with a compact topology.
`TauCeti.ContinuousRep.exists_finiteDimensional_le_and_entries_mem`
puts the matrix entries of one continuous representation over `PadicAlgCl ℓ` in a finite extension
of `ℚ_[ℓ]`. Here we descend a finite diagram: finitely many representations `V i` and finitely many
morphisms `φ k : V (s k) → V (t k)` come from representations and morphisms over one finite
extension `E`, which may be chosen to contain a given one. The argument holds for each algebraic
extension `L / K` with `L` a topological ring if the matrices in the chosen bases define
continuous homomorphisms to the general linear groups and their entries generate a finite
extension of `K`. For `PadicAlgCl ℓ / ℚ_[ℓ]`, open units give continuity and compactness of `Γ`
gives finiteness.

The proof has two steps. For an injective ring homomorphism `f : A → B` that induces the topology of
`A`, a continuous `Γ → GL_n(B)` with entries in the image of `f` is the coefficient change of a
continuous `Γ → GL_n(A)`. A morphism between two coefficient changes descends to `A` exactly when
the entries of its matrix are in the image of `f`, and then in one way only. In particular two
morphisms over `E` that agree over `PadicAlgCl ℓ` are equal, without an enlargement of `E`.

## Main results

* `TauCeti.ContinuousRep.exists_framedMap_eq`: descent of a framed representation along an
  inducing injective ring homomorphism.
* `TauCeti.ContinuousRep.existsUnique_hom_framedMap`: descent of a morphism.
* `TauCeti.ContinuousRep.exists_finiteDimensional_descent_of_matrix`: descent of a finite diagram
  over an algebraic extension `L / K` given continuous matrix homomorphisms in finite bases whose
  entries generate finite extensions of `K`.
* `TauCeti.ContinuousRep.exists_finiteDimensional_descent_of_basis`: the same result for a group
  with continuous inversion and finite entry fields, using the frames of the given bases.
* `TauCeti.ContinuousRep.exists_finiteDimensional_descent`: descent of a finite diagram of
  finite-dimensional representations over `PadicAlgCl ℓ` for a group with a compact topology.

## References

* G. Böckle, M. Harris, C. Khare and J. A. Thorne, *$\hat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Acta Math. 223 (2019), Theorem 4.8.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §6.2, Proposition 6.8.
-/

public section

open Matrix Module TauCeti.CoefficientDescent

namespace TauCeti.ContinuousRep

section Ring

variable {Γ : Type*} [TopologicalSpace Γ] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {A B : Type*} [CommRing A] [TopologicalSpace A]
  [CommRing B] [TopologicalSpace B] {f : A →+* B}

/-- **Descent of a framed representation.** Let `f : A → B` be an injective ring homomorphism such
that `A` has the topology induced by `f`. A continuous `ρ : Γ → GL_n(B)` with entries in the image
of `f` is the coefficient change of a continuous `Γ → GL_n(A)`. -/
theorem exists_framedMap_eq [Group Γ] (hf : Topology.IsInducing f) (hf' : Function.Injective f)
    (ρ : Γ →ₜ* GL n B) (hρ : entries (ρ : Γ →* GL n B) ⊆ Set.range f) :
    ∃ σ : Γ →ₜ* GL n A, framedMap f hf.continuous σ = ρ :=
  let he := Topology.IsEmbedding.mk hf hf'
  ⟨⟨descend hf' hρ, continuous_descend hf'
    (by simpa only [Topology.IsEmbedding.toHomeomorph,
      Equiv.toHomeomorphOfIsInducing_symm_apply] using he.toHomeomorph.symm.continuous)
    ρ.continuous hρ⟩,
    ContinuousMonoidHom.ext fun g ↦ Units.ext <|
      (coe_framedMap_apply f hf.continuous _ g).trans (map_coe_descend hf' hρ g)⟩

/-- **Descent of a morphism.** Let `f : A → B` be a continuous injective ring homomorphism, and let
`φ` be a morphism between the coefficient changes to `B` of two framed representations over `A`. If
the entries of the matrix of `φ` are in the image of `f`, then `φ` comes from exactly one morphism
over `A`. -/
theorem existsUnique_hom_framedMap [Monoid Γ] [IsTopologicalRing A] [IsTopologicalRing B]
    (hf : Continuous f) (hf' : Function.Injective f)
    {ρ : Γ →ₜ* GL n A} {σ : Γ →ₜ* GL m A}
    (φ : Hom (ofFramed (framedMap f hf ρ)) (ofFramed (framedMap f hf σ)))
    (hφ : ∀ i j, φ (Pi.single j 1) i ∈ Set.range f) :
    ∃! ψ : Hom (ofFramed ρ) (ofFramed σ), ∀ v, φ (f ∘ v) = f ∘ ψ v := by
  choose T hT using hφ
  -- `T` is the matrix of `φ`, with entries in `A`.
  have hM : (Matrix.of T).map f = LinearMap.toMatrix' φ.toLinearMap := by
    ext i j
    simpa [LinearMap.toMatrix'_apply] using hT i j
  have key (v : n → A) : φ (f ∘ v) = f ∘ (Matrix.of T *ᵥ v) := by
    rw [← NonUnitalRingHomClass.map_mulVec_comp f, hM, LinearMap.toMatrix'_mulVec,
      Representation.IntertwiningMap.toLinearMap_apply, Hom.toIntertwiningMap_apply]
  refine ⟨Hom.ofContinuousLinearMap (Matrix.of T).mulVecCLM fun g v ↦ hf'.comp_left ?_,
    fun v ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have h := φ.isIntertwining g (f ∘ v)
    rw [ofFramed_apply, ofFramed_apply, coe_framedMap_apply, coe_framedMap_apply,
      NonUnitalRingHomClass.map_mulVec_comp f, key, key,
      NonUnitalRingHomClass.map_mulVec_comp f] at h
    dsimp only
    rw [Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply, ofFramed_apply, ofFramed_apply, h]
  · rw [key, Hom.ofContinuousLinearMap_apply, Matrix.mulVecCLM_apply]
  · refine Hom.ext fun v ↦ hf'.comp_left ?_
    dsimp only
    rw [← hψ v, key, Hom.ofContinuousLinearMap_apply, Matrix.mulVecCLM_apply]

end Ring

/-- **Descent of a finite diagram to a finite coefficient field.** Let `L / K` be an algebraic
extension, with `L` a topological ring, `V i` finitely many continuous representations of `Γ` over
`L` with finite bases `b i`, and `φ k : V (s k) → V (t k)` finitely many morphisms. Suppose that
continuous homomorphisms `r i` give the matrices in these bases and their entries generate finite
extensions of `K`. Then every finite `K₀ / K` in `L` is contained in a finite `E / K` such that all
`V i` and all `φ k` come from continuous representations and morphisms over `E`. -/
theorem exists_finiteDimensional_descent_of_matrix {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [TopologicalSpace L] [IsTopologicalRing L] {ι κ : Type*} [Finite ι] [Finite κ] {n : ι → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module L (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, IsModuleTopology L (V i)]
    (b : ∀ i, Basis (n i) L (V i)) (ρ : ∀ i, ContinuousRep Γ L (V i))
    (r : ∀ i, Γ →ₜ* GL (n i) L)
    (hr : ∀ i g, (r i g : Matrix (n i) (n i) L) = LinearMap.toMatrix (b i) (b i) (ρ i g))
    [∀ i, FiniteDimensional K (entryField K (r i : Γ →* GL (n i) L))]
    {s t : κ → ι} (φ : ∀ k, Hom (ρ (s k)) (ρ (t k))) (K₀ : IntermediateField K L)
    [FiniteDimensional K K₀] :
    ∃ E : IntermediateField K L, K₀ ≤ E ∧ FiniteDimensional K E ∧
      ∃ (σ : ∀ i, Γ →ₜ* GL (n i) E)
        (e : ∀ i, Iso (ofFramed (framedMap (algebraMap E L) continuous_subtypeVal (σ i))) (ρ i))
        (ψ : ∀ k, Hom (ofFramed (σ (s k))) (ofFramed (σ (t k)))),
        ∀ k v, φ k (e (s k) (algebraMap E L ∘ v)) = e (t k) (algebraMap E L ∘ ψ k v) := by
  -- The matrix of `φ k` in the bases `b`.
  let T (k : κ) := LinearMap.toMatrix (b (s k)) (b (t k)) (φ k).toLinearMap
  let S : Set L := ⋃ k, ⋃ i, Set.range (T k i)
  have hS : S.Finite := Set.finite_iUnion fun k ↦ Set.finite_iUnion fun i ↦ Set.finite_range _
  have : FiniteDimensional K (IntermediateField.adjoin K S) :=
    have := hS.to_subtype
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E := K₀ ⊔ (⨆ i, entryField K (r i : Γ →* GL (n i) L)) ⊔ IntermediateField.adjoin K S
  have hE (i : ι) : entryField K (r i : Γ →* GL (n i) L) ≤ E :=
    (le_iSup (fun i ↦ entryField K (r i : Γ →* GL (n i) L)) i).trans
      (le_sup_right.trans le_sup_left)
  have hTE (k i j) : T k i j ∈ E :=
    le_sup_right (a := K₀ ⊔ ⨆ i, entryField K (r i : Γ →* GL (n i) L))
      (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨k, i, j, rfl⟩))
  have hinj : Function.Injective (algebraMap E L) := Subtype.val_injective
  -- The representations: `σ i` is the frame of `ρ i`, and `e i` is given by the basis `b i`.
  have hσ (i : ι) : ∃ (σ : Γ →ₜ* GL (n i) E)
      (e : Iso (ofFramed (framedMap (algebraMap E L) continuous_subtypeVal σ)) (ρ i)),
      (∀ v, e v = (b i).equivFun.symm v) ∧ ∀ x, e.symm x = (b i).equivFun x := by
    obtain ⟨σ, hσ⟩ := exists_framedMap_eq (f := algebraMap E L) .subtypeVal hinj
      (r i) (entries_subset_range_of_le K (hE i))
    refine ⟨σ, ?_⟩
    rw [hσ]
    exact ⟨ofFramedIsoOfEqToMatrix (b i) (ρ i) (r i) (hr i),
      ofFramedIsoOfEqToMatrix_apply (b i) (ρ i) (r i) (hr i),
      ofFramedIsoOfEqToMatrix_symm_apply (b i) (ρ i) (r i) (hr i)⟩
  choose σ e he he' using hσ
  -- The morphisms: `φ k` in the coordinates of the bases has the matrix `T k`.
  have hψ (k : κ) := existsUnique_hom_framedMap (f := algebraMap E L)
    continuous_subtypeVal hinj (((e (t k)).symm.toHom.comp (φ k)).comp (e (s k)).toHom)
    fun i j ↦ ⟨⟨T k i j, hTE k i j⟩, by
      simp [T, LinearMap.toMatrix_apply, he, he', Pi.single_apply]⟩
  choose ψ hψ using fun k ↦ (hψ k).exists
  refine ⟨E, le_sup_left.trans le_sup_left, inferInstance, σ, e, ψ, fun k v ↦ ?_⟩
  rw [← hψ k v]
  simp

/-- **Descent of a finite diagram to a finite coefficient field.** Let `L / K` be an algebraic
extension, `L` a topological ring and `Γ` a group with continuous inversion. Let `V i` be finitely
many continuous representations of `Γ` over `L` with finite bases `b i`, and let `φ k` be finitely
many morphisms `V (s k) → V (t k)`. If the matrix
entries of each `V i` in the basis `b i` generate a finite extension of `K`, then every finite
`K₀ / K` in `L` is contained in a finite `E / K` such that all `V i` and all `φ k` are extensions of
scalars of continuous representations and of morphisms over `E`. -/
theorem exists_finiteDimensional_descent_of_basis {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [ContinuousInv Γ] {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [TopologicalSpace L] [IsTopologicalRing L] {ι κ : Type*} [Finite ι] [Finite κ] {n : ι → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module L (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, IsModuleTopology L (V i)]
    (b : ∀ i, Basis (n i) L (V i)) (ρ : ∀ i, ContinuousRep Γ L (V i))
    [∀ i, FiniteDimensional K (entryField K (frame (b i) (ρ i) : Γ →* GL (n i) L))]
    {s t : κ → ι} (φ : ∀ k, Hom (ρ (s k)) (ρ (t k))) (K₀ : IntermediateField K L)
    [FiniteDimensional K K₀] :
    ∃ E : IntermediateField K L, K₀ ≤ E ∧ FiniteDimensional K E ∧
      ∃ (σ : ∀ i, Γ →ₜ* GL (n i) E)
        (e : ∀ i, Iso (ofFramed (framedMap (algebraMap E L) continuous_subtypeVal (σ i))) (ρ i))
        (ψ : ∀ k, Hom (ofFramed (σ (s k))) (ofFramed (σ (t k)))),
        ∀ k v, φ k (e (s k) (algebraMap E L ∘ v)) = e (t k) (algebraMap E L ∘ ψ k v) :=
  exists_finiteDimensional_descent_of_matrix b ρ (fun i ↦ frame (b i) (ρ i))
    (fun i ↦ coe_frame_apply (b i) (ρ i)) φ K₀

/-- **Descent of a finite diagram from `PadicAlgCl ℓ`.** Let `Γ` be a group with a compact topology,
`V i` finitely many continuous finite-dimensional representations of `Γ` over `PadicAlgCl ℓ`, and
`φ k : V (s k) → V (t k)` finitely many morphisms. Every finite `K₀ / ℚ_[ℓ]` is contained in a
finite `E / ℚ_[ℓ]` such that all `V i` and all `φ k` are extensions of scalars of continuous
representations and of morphisms over `E`. -/
theorem exists_finiteDimensional_descent {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [CompactSpace Γ] (ℓ : ℕ) [Fact ℓ.Prime] {ι κ : Type*} [Finite ι]
    [Finite κ] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, FiniteDimensional (PadicAlgCl ℓ) (V i)] [∀ i, TopologicalSpace (V i)]
    [∀ i, IsModuleTopology (PadicAlgCl ℓ) (V i)] (ρ : ∀ i, ContinuousRep Γ (PadicAlgCl ℓ) (V i))
    {s t : κ → ι} (φ : ∀ k, Hom (ρ (s k)) (ρ (t k)))
    (K₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] K₀] :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), K₀ ≤ E ∧ FiniteDimensional ℚ_[ℓ] E ∧
      ∃ (σ : ∀ i, Γ →ₜ* GL (Fin (finrank (PadicAlgCl ℓ) (V i))) E)
        (e : ∀ i, Iso (ofFramed (framedMap (algebraMap E (PadicAlgCl ℓ))
          continuous_subtypeVal (σ i))) (ρ i))
        (ψ : ∀ k, Hom (ofFramed (σ (s k))) (ofFramed (σ (t k)))),
        ∀ k v, φ k (e (s k) (algebraMap E (PadicAlgCl ℓ) ∘ v)) =
          e (t k) (algebraMap E (PadicAlgCl ℓ) ∘ ψ k v) := by
  let n (i : ι) := Fin (finrank (PadicAlgCl ℓ) (V i))
  let b (i : ι) := finBasis (PadicAlgCl ℓ) (V i)
  let m (i : ι) : Γ →* GL (n i) (PadicAlgCl ℓ) :=
    (Units.map (LinearMap.toMatrixAlgEquiv (b i)).toMonoidHom).comp
      (ρ i).toRepresentation.asGroupHom
  have hm (i : ι) (g : Γ) :
      (m i g : Matrix (n i) (n i) (PadicAlgCl ℓ)) = LinearMap.toMatrix (b i) (b i) (ρ i g) := by
    ext j k
    simp [m, Representation.asGroupHom_apply, LinearMap.toMatrixAlgEquiv_apply,
      LinearMap.toMatrix_apply]
  have hc (i : ι) : Continuous (m i) := by
    apply IsOpenUnits.isOpenEmbedding_unitsVal.isInducing.continuous_iff.2
    exact ((ρ i).continuous_toMatrix (b i)).congr fun g ↦ (hm i g).symm
  let r (i : ι) : Γ →ₜ* GL (n i) (PadicAlgCl ℓ) := ⟨m i, hc i⟩
  have (i : ι) := finiteDimensional_entryField_padicAlgCl ℓ (map_continuous (r i))
  exact exists_finiteDimensional_descent_of_matrix b ρ r hm φ K₀

end TauCeti.ContinuousRep
