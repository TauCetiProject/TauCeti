/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

/-!
# Site coarse-graining of quantum-spin local algebras

Given an embedding `site : M × F ↪ L` packing finite blocks indexed by `F` into super-sites indexed
by `M`, a region `B : Finset M` lifts to the elementary-site region
`TauCeti.QuantumSpin.coarseRegion site B`. Configurations identify via
`TauCeti.QuantumSpin.coarseConfigEquiv`, inducing a `⋆`-algebra equivalence
`TauCeti.QuantumSpin.coarseGrainStarAlgEquiv` between the local algebra on `coarseRegion site B`
with local basis `S` and the local algebra on `B` with super-site basis `F → S`. This equivalence
commutes with local-algebra inclusions (`TauCeti.QuantumSpin.coarseGrainStarAlgEquiv_inclusion`).
-/

public section

noncomputable section

open Matrix

namespace TauCeti.QuantumSpin

variable {M F L S : Type*} [Fintype F]

/-- The region of elementary sites belonging to the blocks indexed by `B`. -/
def coarseRegion (site : M × F ↪ L) (B : Finset M) : Finset L :=
  (B ×ˢ Finset.univ).map site

/-- Unfolding lemma for `coarseRegion`. -/
theorem coarseRegion_def (site : M × F ↪ L) (B : Finset M) :
    coarseRegion site B = (B ×ˢ Finset.univ).map site :=
  (rfl)

/-- Membership in `coarseRegion site B` means belonging to the block of some `m ∈ B`. -/
@[simp]
theorem mem_coarseRegion (site : M × F ↪ L) (B : Finset M) (x : L) :
    x ∈ coarseRegion site B ↔ ∃ m ∈ B, ∃ f : F, site (m, f) = x := by
  simp [coarseRegion]

/-- `coarseRegion` is monotone with respect to inclusion of super-site regions. -/
theorem coarseRegion_mono (site : M × F ↪ L) {B B' : Finset M}
    (h : B ⊆ B') : coarseRegion site B ⊆ coarseRegion site B' :=
  Finset.map_subset_map.2 (Finset.product_subset_product h (Finset.Subset.refl _))

/-- The cardinality of a coarse-grained region is the number of blocks times the block size. -/
@[simp]
theorem card_coarseRegion (site : M × F ↪ L) (B : Finset M) :
    (coarseRegion site B).card = B.card * Fintype.card F := by
  simp [coarseRegion]

/-- Configurations on the coarse-grained region `coarseRegion site B` identify with
configurations on the super-sites `B` with local basis `F → S`. -/
def coarseConfigEquiv (site : M × F ↪ L) (B : Finset M) :
    (coarseRegion site B → S) ≃ (B → (F → S)) :=
  (Equiv.arrowCongr
    (((Finset.equivMap site (B ×ˢ (Finset.univ : Finset F))).symm.trans
      (Equiv.Finset.prod B Finset.univ)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeUnivEquiv Finset.mem_univ)))
    (Equiv.refl S)).trans (Equiv.curry _ _ _)

/-- Evaluating `coarseConfigEquiv` reads the elementary configuration at `site (m, f)`. -/
@[simp]
theorem coarseConfigEquiv_apply (site : M × F ↪ L) (B : Finset M)
    (σ : coarseRegion site B → S) (m : B) (f : F) :
    coarseConfigEquiv site B σ m f = σ ⟨site (m.val, f), by simp [coarseRegion, m.property]⟩ :=
  (rfl)

/-- Evaluating the inverse of `coarseConfigEquiv` at the elementary site `site (m, f)` reads the
`f`-th component of the super-site configuration at `m`. -/
@[simp]
theorem coarseConfigEquiv_symm_apply (site : M × F ↪ L) (B : Finset M)
    (σ : B → (F → S)) (m : B) (f : F) :
    (coarseConfigEquiv site B).symm σ ⟨site (m.val, f), by simp [coarseRegion, m.property]⟩ =
      σ m f := by
  exact congrFun (congrFun ((coarseConfigEquiv site B).apply_symm_apply σ) m) f

/-- Reindexing `⋆`-algebra equivalence between the local algebra of `coarseRegion site B` with
basis `S` and the local algebra of `B` with coarse-grained basis `F → S`. -/
def coarseGrainStarAlgEquiv (R A : Type*) [DecidableEq M] [DecidableEq L] [DecidableEq F]
    [Fintype S] [AddCommMonoid A] [Mul A] [SMul R A] [Star A] (site : M × F ↪ L) (B : Finset M) :
    Matrix (coarseRegion site B → S) (coarseRegion site B → S) A ≃⋆ₐ[R]
      Matrix (B → (F → S)) (B → (F → S)) A :=
  Matrix.reindexStarAlgEquiv R A (coarseConfigEquiv site B)

/-- `coarseGrainStarAlgEquiv` is `Matrix.reindexStarAlgEquiv` along `coarseConfigEquiv`. -/
theorem coarseGrainStarAlgEquiv_def (R A : Type*) [DecidableEq M] [DecidableEq L] [DecidableEq F]
    [Fintype S] [AddCommMonoid A] [Mul A] [SMul R A] [Star A] (site : M × F ↪ L) (B : Finset M) :
    coarseGrainStarAlgEquiv (S := S) R A site B =
      Matrix.reindexStarAlgEquiv R A (coarseConfigEquiv site B) :=
  (rfl)

/-- Entrywise formula for `coarseGrainStarAlgEquiv`. -/
@[simp]
theorem coarseGrainStarAlgEquiv_apply (R : Type*) {A : Type*} [DecidableEq M] [DecidableEq L]
    [DecidableEq F] [Fintype S] [AddCommMonoid A] [Mul A] [SMul R A] [Star A]
    (site : M × F ↪ L) (B : Finset M)
    (x : Matrix (coarseRegion site B → S) (coarseRegion site B → S) A) (σ τ : B → (F → S)) :
    coarseGrainStarAlgEquiv R A site B x σ τ =
      x ((coarseConfigEquiv site B).symm σ) ((coarseConfigEquiv site B).symm τ) := by
  simp [coarseGrainStarAlgEquiv_def, coe_reindexStarAlgEquiv, reindex_apply]

/-- Entrywise formula for the inverse of `coarseGrainStarAlgEquiv`. -/
@[simp]
theorem coarseGrainStarAlgEquiv_symm_apply (R : Type*) {A : Type*} [DecidableEq M] [DecidableEq L]
    [DecidableEq F] [Fintype S] [AddCommMonoid A] [Mul A] [SMul R A] [Star A]
    (site : M × F ↪ L) (B : Finset M)
    (y : Matrix (B → (F → S)) (B → (F → S)) A) (σ τ : coarseRegion site B → S) :
    (coarseGrainStarAlgEquiv R A site B).symm y σ τ =
      y (coarseConfigEquiv site B σ) (coarseConfigEquiv site B τ) := by
  simp [coarseGrainStarAlgEquiv_def, symm_reindexStarAlgEquiv, coe_reindexStarAlgEquiv,
    reindex_apply]

/-- Coarse-graining commutes with local-algebra inclusions. -/
theorem coarseGrainStarAlgEquiv_inclusion (R : Type*) {A : Type*} [DecidableEq M] [DecidableEq L]
    [DecidableEq F] [Fintype S] [DecidableEq S] [CommSemiring A] [StarRing A] [SMul R A]
    (site : M × F ↪ L) {B B' : Finset M} (h : B ⊆ B')
    (x : Matrix (coarseRegion site B → S) (coarseRegion site B → S) A) :
    coarseGrainStarAlgEquiv R A site B' (inclusion (coarseRegion_mono site h) x) =
      inclusion h (coarseGrainStarAlgEquiv R A site B x) := by
  ext σ τ
  simp only [coarseGrainStarAlgEquiv_apply, inclusion_apply]
  have hagree :
      (∀ i : coarseRegion site B', (i : L) ∉ coarseRegion site B →
        (coarseConfigEquiv site B').symm σ i = (coarseConfigEquiv site B').symm τ i) ↔
      (∀ m : B', (m : M) ∉ B → σ m = τ m) := by
    refine ⟨fun H m hm => funext fun f => ?_, fun H => ?_⟩
    · have hnot : site (m.val, f) ∉ coarseRegion site B := by simpa [coarseRegion] using hm
      simpa only [coarseConfigEquiv_symm_apply] using
        H ⟨site (m.val, f), by simp [coarseRegion, m.property]⟩ hnot
    · rw [Finset.forall_coe]
      exact Finset.forall_mem_map.2 fun ⟨m, f⟩ hmf hnot => by
        have hm : m ∈ B' := (Finset.mem_product.1 hmf).1
        have hmB : m ∉ B := fun hmB => hnot
          ((Finset.mem_map' site).2 (Finset.mem_product.2 ⟨hmB, Finset.mem_univ f⟩))
        rw [coarseConfigEquiv_symm_apply site B' σ ⟨m, hm⟩ f,
          coarseConfigEquiv_symm_apply site B' τ ⟨m, hm⟩ f]
        exact congrFun (H ⟨m, hm⟩ hmB) f
  have harg (ρ : B' → (F → S)) :
      Finset.restrict₂ (π := fun _ => S) (coarseRegion_mono site h)
        ((coarseConfigEquiv site B').symm ρ) =
      (coarseConfigEquiv site B).symm (Finset.restrict₂ (π := fun _ => F → S) h ρ) := by
    apply (coarseConfigEquiv site B).injective
    funext m f
    rw [Equiv.apply_symm_apply, coarseConfigEquiv_apply, Finset.restrict₂_def]
    exact coarseConfigEquiv_symm_apply site B' ρ ⟨m.val, h m.property⟩ f
  refine if_congr hagree ?_ rfl
  rw [harg σ, harg τ]

end TauCeti.QuantumSpin
