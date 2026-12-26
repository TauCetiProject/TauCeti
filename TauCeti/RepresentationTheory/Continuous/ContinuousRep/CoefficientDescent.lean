/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.BaireDescent
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom

import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Descent of representations and their morphisms to a finite coefficient field

Let `Γ` be a compact group. `TauCeti.ContinuousRep.exists_finiteDimensional_le_and_entries_mem`
puts the matrix entries of one continuous representation over `PadicAlgCl ℓ` in a finite extension
of `ℚ_[ℓ]`. Here we descend a finite diagram: finitely many representations `V i` and finitely many
morphisms `φ k : V (s k) → V (t k)` come from representations and morphisms over one finite
extension `E`, which may be chosen to contain a given one.

The proof has two steps. For an injective ring homomorphism `f : A → B` that induces the topology of
`A`, a continuous `Γ → GL_n(B)` with entries in the image of `f` is the coefficient change of a
continuous `Γ → GL_n(A)`. A morphism between two coefficient changes descends to `A` exactly when
the entries of its matrix are in the image of `f`, and then in one way only. In particular two
morphisms over `E` that agree over `PadicAlgCl ℓ` are equal, without an enlargement of `E`.

## Main results

* `TauCeti.ContinuousRep.exists_framedMap_eq`: descent of a framed representation along an
  inducing injective ring homomorphism.
* `TauCeti.ContinuousRep.existsUnique_hom_framedMap`: descent of a morphism.
* `TauCeti.ContinuousRep.exists_finiteDimensional_descent`: descent of a finite diagram of
  representations over `PadicAlgCl ℓ` to a finite extension of `ℚ_[ℓ]`.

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

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {A B : Type*} [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {f : A →+* B}

omit [IsTopologicalRing A] [IsTopologicalRing B] in
/-- **Descent of a framed representation.** Let `f : A → B` be an injective ring homomorphism such
that `A` has the topology induced by `f`. A continuous `ρ : Γ → GL_n(B)` with entries in the image
of `f` is the coefficient change of a continuous `Γ → GL_n(A)`. -/
theorem exists_framedMap_eq [ContinuousInv Γ] (hf : Topology.IsInducing f)
    (hf' : Function.Injective f) (ρ : Γ →ₜ* GL n B)
    (hρ : entries (ρ : Γ →* GL n B) ⊆ Set.range f) :
    ∃ σ : Γ →ₜ* GL n A, framedMap f hf.continuous σ = ρ :=
  ⟨⟨descend hf' hρ, (MonoidHom.continuous_iff_continuous_matrix_elem _).2 fun i j ↦
      hf.continuous_iff.2 <| by
        simpa only [Function.comp_def, map_descend_apply] using
          (MonoidHom.continuous_iff_continuous_matrix_elem (ρ : Γ →* GL n B)).1
            (map_continuous ρ) i j⟩,
    ContinuousMonoidHom.ext fun g ↦ Units.ext <|
      (coe_framedMap_apply f hf.continuous _ g).trans (map_coe_descend hf' hρ g)⟩

omit [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace B] [IsTopologicalRing B]
  [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- `RingHom.map_mulVec` as an equation of vectors. -/
private theorem map_mulVec_comp (M : Matrix m n A) (v : n → A) :
    M.map f *ᵥ (f ∘ v) = f ∘ (M *ᵥ v) :=
  funext fun i ↦ (RingHom.map_mulVec f M v i).symm

/-- **Descent of a morphism.** Let `f : A → B` be a continuous injective ring homomorphism, and let
`φ` be a morphism between the coefficient changes to `B` of two framed representations over `A`. If
the entries of the matrix of `φ` are in the image of `f`, then `φ` comes from exactly one morphism
over `A`. -/
theorem existsUnique_hom_framedMap (hf : Continuous f) (hf' : Function.Injective f)
    {ρ : Γ →ₜ* GL n A} {σ : Γ →ₜ* GL m A}
    (φ : Hom (ofFramed (framedMap f hf ρ)) (ofFramed (framedMap f hf σ)))
    (hφ : ∀ i j, φ (Pi.single j 1) i ∈ Set.range f) :
    ∃! ψ : Hom (ofFramed ρ) (ofFramed σ), ∀ v, φ (f ∘ v) = f ∘ ψ v := by
  choose T hT using hφ
  -- `T` is the matrix of `φ`, with entries in `A`.
  have key (v : n → A) : φ (f ∘ v) = f ∘ (Matrix.of T *ᵥ v) := by
    have hv : f ∘ v = ∑ j, f (v j) • Pi.single j (1 : B) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    ext i
    rw [hv, map_sum, Finset.sum_apply, Function.comp_apply, Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, Pi.smul_apply, ← hT, smul_eq_mul, ← map_mul, mul_comm, Matrix.of_apply]
  let L : (n → A) →L[A] (m → A) :=
    ⟨(Matrix.of T).mulVecLin, continuous_const.matrix_mulVec continuous_id⟩
  have hL (v : n → A) : L v = Matrix.of T *ᵥ v := rfl
  refine ⟨Hom.ofContinuousLinearMap L fun g v ↦ hf'.comp_left ?_, fun v ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have h := φ.isIntertwining g (f ∘ v)
    rw [ofFramed_apply, ofFramed_apply, coe_framedMap_apply, coe_framedMap_apply, map_mulVec_comp,
      key, key, map_mulVec_comp] at h
    dsimp only
    rw [hL, hL, ofFramed_apply, ofFramed_apply, h]
  · rw [key, Hom.ofContinuousLinearMap_apply, hL]
  · refine Hom.ext fun v ↦ hf'.comp_left ?_
    dsimp only
    rw [← hψ v, key, Hom.ofContinuousLinearMap_apply, hL]

end Ring

/-- **Descent of a finite diagram to a finite coefficient field.** Let `Γ` be a compact group,
`V i` finitely many continuous finite-dimensional representations of `Γ` over `PadicAlgCl ℓ`, and
`φ k : V (s k) → V (t k)` finitely many morphisms. Every finite `K₀ / ℚ_[ℓ]` is contained in a
finite `E / ℚ_[ℓ]` such that all `V i` and all `φ k` are extensions of scalars of continuous
representations and of morphisms over `E`. -/
theorem exists_finiteDimensional_descent {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] (ℓ : ℕ) [Fact ℓ.Prime] {ι κ : Type*} [Finite ι]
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
  let b (i : ι) := finBasis (PadicAlgCl ℓ) (V i)
  let r (i : ι) : Γ →* GL (Fin (finrank (PadicAlgCl ℓ) (V i))) (PadicAlgCl ℓ) := frame (b i) (ρ i)
  -- The matrix of `φ k` in the bases `b`.
  let T (k : κ) := LinearMap.toMatrix (b (s k)) (b (t k)) (φ k).toLinearMap
  let S : Set (PadicAlgCl ℓ) := ⋃ k, ⋃ i, Set.range (T k i)
  have hS : S.Finite := Set.finite_iUnion fun k ↦ Set.finite_iUnion fun i ↦ Set.finite_range _
  have (i : ι) : FiniteDimensional ℚ_[ℓ] (entryField ℚ_[ℓ] (r i)) :=
    finiteDimensional_entryField_padicAlgCl ℓ (ρ := r i) (map_continuous (frame (b i) (ρ i)))
  have : FiniteDimensional ℚ_[ℓ] (IntermediateField.adjoin ℚ_[ℓ] S) :=
    have := hS.to_subtype
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E := K₀ ⊔ (⨆ i, entryField ℚ_[ℓ] (r i)) ⊔
    IntermediateField.adjoin ℚ_[ℓ] S
  have hE (i : ι) : entryField ℚ_[ℓ] (r i) ≤ E :=
    (le_iSup (fun i ↦ entryField ℚ_[ℓ] (r i)) i).trans
      (le_sup_right.trans le_sup_left)
  have hTE (k i j) : T k i j ∈ E :=
    le_sup_right (a := K₀ ⊔ ⨆ i, entryField ℚ_[ℓ] (r i))
      (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨k, i, j, rfl⟩))
  have hinj : Function.Injective (algebraMap E (PadicAlgCl ℓ)) := Subtype.val_injective
  -- The representations: `σ i` is the frame of `ρ i`, and `e i` is given by the basis `b i`.
  have hσ (i : ι) : ∃ (σ : Γ →ₜ* GL (Fin (finrank (PadicAlgCl ℓ) (V i))) E)
      (e : Iso (ofFramed (framedMap (algebraMap E (PadicAlgCl ℓ)) continuous_subtypeVal σ))
        (ρ i)), ∀ v, e v = (b i).equivFun.symm v := by
    obtain ⟨σ, hσ⟩ := exists_framedMap_eq (f := algebraMap E (PadicAlgCl ℓ)) .subtypeVal hinj
      (frame (b i) (ρ i)) (entries_subset_range_of_le ℚ_[ℓ] (hE i))
    refine ⟨σ, ?_⟩
    rw [hσ]
    exact ⟨ofFramedFrameIso (b i) (ρ i), ofFramedFrameIso_apply (b i) (ρ i)⟩
  choose σ e he using hσ
  -- The morphisms: `φ k` in the coordinates of the bases has the matrix `T k`.
  have hψ (k : κ) := existsUnique_hom_framedMap (f := algebraMap E (PadicAlgCl ℓ))
    continuous_subtypeVal hinj (((e (t k)).symm.toHom.comp (φ k)).comp (e (s k)).toHom)
    fun i j ↦ ⟨⟨T k i j, hTE k i j⟩, by
      have hsymm (x : V (t k)) : (e (t k)).symm x = (b (t k)).equivFun x := by
        rw [← (b (t k)).equivFun.apply_symm_apply ((e (t k)).symm x), ← he, Iso.apply_symm_apply]
      simp [T, LinearMap.toMatrix_apply, he, hsymm, Pi.single_apply]⟩
  choose ψ hψ using fun k ↦ (hψ k).exists
  refine ⟨E, le_sup_left.trans le_sup_left, inferInstance, σ, e, ψ, fun k v ↦ ?_⟩
  rw [← hψ k v]
  simp

end TauCeti.ContinuousRep
