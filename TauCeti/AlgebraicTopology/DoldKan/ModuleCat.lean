/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Tactic.Abel
import TauCeti.AlgebraicTopology.SimplicialObject.Elementwise

/-!
# Elementwise Dold–Kan facts for simplicial modules

For a simplicial module `G` over a ring `R`, this file records elementwise facts about the
alternating face map complex `C(G)` and Mathlib's Dold–Kan projector
`AlgebraicTopology.DoldKan.PInfty`, and packages the homotopy equivalence between the normalized
Moore complex `N(G)` and `C(G)` as an `R`-linear isomorphism on homology.

## Main declarations

* `CategoryTheory.SimplicialObject.alternatingFaceMapComplex_d_apply_of_δ_succ_eq_zero`: on an
  element whose faces `δᵢ`, `i ≥ 1`, vanish, the differential of `C(G)` is the face `δ₀`.
* `CategoryTheory.SimplicialObject.alternatingFaceMapComplex_d_σ_zero_δ_zero_apply`: in positive
  degrees, the composite `s₀ d₀` commutes with the differential of `C(G)`.
* `CategoryTheory.SimplicialObject.δ_succ_PInfty_f_apply`,
  `CategoryTheory.SimplicialObject.PInfty_f_apply_of_δ_succ_eq_zero`: the values of `PInfty` have
  vanishing faces `δᵢ` for `i ≥ 1`, and `PInfty` fixes such elements.
* `CategoryTheory.SimplicialObject.QInfty_f_apply_eq_self_of_PInfty_f_apply_eq_zero`: the
  complementary projector `QInfty` fixes the elements killed by `PInfty`.
* `CategoryTheory.SimplicialObject.δ_PInfty_f_apply_of_d_eq_zero`,
  `CategoryTheory.SimplicialObject.exists_d_add_eq_PInfty_f_apply`: on a cycle `z` of `C(G)`, every
  face of `PInfty z` vanishes, and `PInfty z - z` is a boundary.
* `CategoryTheory.SimplicialObject.alternatingFaceMapComplex_exactAt_succ_iff`: `C(G)` is exact in
  degree `n + 1` exactly when every `(n + 1)`-simplex with all faces zero is a boundary.
* `CategoryTheory.SimplicialObject.toNormalizedMooreComplexHomology`: the isomorphism
  `H_k(C(G)) ≃ₗ[R] H_k(N(G))`, with its naturality
  (`CategoryTheory.SimplicialObject.toNormalizedMooreComplexHomology_homologyMap`).
-/

public noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicTopology AlgebraicTopology.DoldKan DoldKan

namespace CategoryTheory.SimplicialObject

variable {R : Type*} [Ring R] (G : SimplicialObject (ModuleCat.{u} R)) {n : ℕ}

/-! ### Elementwise facts about the alternating face map complex -/

/-- The differential of the alternating face map complex of a simplicial module, on an element. -/
lemma alternatingFaceMapComplex_d_apply (z : G _⦋n + 1⦌) :
    ((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 1) n z =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • G.δ i z := by
  simp

/-- On an element whose faces `δᵢ`, `i ≥ 1`, vanish, the differential of the alternating face map
complex is the face `δ₀`. -/
lemma alternatingFaceMapComplex_d_apply_of_δ_succ_eq_zero {z : G _⦋n + 1⦌}
    (hz : ∀ i : Fin (n + 1), G.δ i.succ z = 0) :
    ((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 1) n z = G.δ 0 z := by
  rw [alternatingFaceMapComplex_d_apply]
  simp [Fin.sum_univ_succ, hz]

/-- On an element whose faces other than the last one vanish, the differential of the alternating
face map complex is the last face, up to sign. -/
lemma alternatingFaceMapComplex_d_apply_of_δ_castSucc_eq_zero {z : G _⦋n + 1⦌}
    (hz : ∀ i : Fin (n + 1), G.δ i.castSucc z = 0) :
    ((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 1) n z =
      (-1 : ℤ) ^ (n + 1) • G.δ (Fin.last (n + 1)) z := by
  rw [alternatingFaceMapComplex_d_apply]
  simp [Fin.sum_univ_castSucc, hz]

/-- In positive degrees, the composite `s₀ d₀` commutes with the differential of the alternating
face map complex. -/
lemma alternatingFaceMapComplex_d_σ_zero_δ_zero_apply (z : G _⦋n + 2⦌) :
    ((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 2) (n + 1) (G.σ 0 (G.δ 0 z)) =
      G.σ 0 (G.δ 0 (((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 2) (n + 1) z)) := by
  -- The faces of `s₀ d₀ z` of index zero and one cancel, and so do the terms `s₀ d₀ d₀ z` and
  -- `s₀ d₀ d₁ z` on the right-hand side.
  have h₀ : G.δ 0 (G.σ 0 (G.δ 0 z)) = G.δ 0 z := G.δ_comp_σ_self_apply 0 _
  have h₁ : G.δ (Fin.succ 0) (G.σ 0 (G.δ 0 z)) = G.δ 0 z := G.δ_comp_σ_succ_apply 0 _
  have h₂ : G.δ 0 (G.δ (Fin.succ 0) z) = G.δ 0 (G.δ 0 z) := G.δ_comp_δ_apply le_rfl z
  have h (i : Fin (n + 1)) :
      G.δ i.succ.succ (G.σ 0 (G.δ 0 z)) = G.σ 0 (G.δ 0 (G.δ i.succ.succ z)) := by
    refine (G.δ_comp_σ_of_gt_apply (j := 0) i.succ_pos (G.δ 0 z)).trans (congrArg _ ?_)
    exact (G.δ_comp_δ_apply (Fin.zero_le i.succ) z).symm
  rw [alternatingFaceMapComplex_d_apply, alternatingFaceMapComplex_d_apply]
  simp only [Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 1), map_add, map_sum,
    map_zsmul, h₀, h₁, h₂, h, Fin.val_zero, Fin.val_succ, pow_zero, zero_add, pow_one, one_smul,
    neg_smul, map_neg]
  abel

/-- The faces `δᵢ`, `i ≥ 1`, vanish on the values of the projector `PInfty`. -/
lemma δ_succ_PInfty_f_apply (z : G _⦋n + 1⦌) (i : Fin (n + 1)) :
    G.δ i.succ ((PInfty.f (n + 1) : G _⦋n + 1⦌ ⟶ G _⦋n + 1⦌) z) = 0 := by
  have := (HigherFacesVanish.of_P (X := G) (n + 1) n) i (by omega)
  rw [← PInfty_f] at this
  exact congr($this z)

/-- The projector `PInfty` fixes the elements whose faces `δᵢ`, `i ≥ 1`, vanish. -/
lemma PInfty_f_apply_of_δ_succ_eq_zero {z : G _⦋n + 1⦌}
    (hz : ∀ i : Fin (n + 1), G.δ i.succ z = 0) :
    (PInfty.f (n + 1) : G _⦋n + 1⦌ ⟶ G _⦋n + 1⦌) z = z := by
  let N : Submodule R (G _⦋n + 1⦌) := ⨅ i : Fin (n + 1), LinearMap.ker (G.δ i.succ).hom
  have hv : HigherFacesVanish (n + 1) (ModuleCat.ofHom N.subtype ≫ 𝟙 (G _⦋n + 1⦌)) :=
    fun i _ ↦ by ext ⟨z, hz⟩; exact (Submodule.mem_iInf _).1 hz i
  have := hv.comp_P_eq_self
  rw [Category.comp_id, ← PInfty_f] at this
  exact congr($this ⟨z, (Submodule.mem_iInf _).2 hz⟩)

/-- A chain killed by the idempotent `PInfty` is fixed by the complementary idempotent `QInfty`. -/
lemma QInfty_f_apply_eq_self_of_PInfty_f_apply_eq_zero {x : G _⦋n⦌}
    (hx : (PInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌) x = 0) : (QInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌) x = x := by
  have h := ConcreteCategory.congr_hom (PInfty_f_add_QInfty_f (X := G) n) x
  simpa [hx] using h

/-- On a cycle of the alternating face map complex, every face of the value of the projector
`PInfty` vanishes, including `δ₀`. -/
lemma δ_PInfty_f_apply_of_d_eq_zero {z : G _⦋n + 1⦌} (hz : K[G].d (n + 1) n z = 0)
    (i : Fin (n + 2)) :
    G.δ i ((PInfty.f (n + 1) : G _⦋n + 1⦌ ⟶ G _⦋n + 1⦌) z) = 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [← alternatingFaceMapComplex_d_apply_of_δ_succ_eq_zero G (δ_succ_PInfty_f_apply G z),
      HomologicalComplex.Hom.comm_apply, hz, map_zero]
  | succ i => exact δ_succ_PInfty_f_apply G z i

/-- A cycle `z` of the alternating face map complex differs from its image under the projector
`PInfty` by a boundary, given by the homotopy `homotopyPInftyToId` from `PInfty` to the
identity. -/
lemma exists_d_add_eq_PInfty_f_apply {z : K[G].X (n + 1)} (hz : K[G].d (n + 1) n z = 0) :
    ∃ y : G _⦋n + 2⦌, K[G].d (n + 2) (n + 1) y + z = (PInfty (X := G)).f (n + 1) z := by
  let H := homotopyPInftyToId G
  refine ⟨H.hom (n + 1) (n + 2) z, ?_⟩
  have h := congr(($(H.comm (n + 1))).hom z)
  rw [dNext_eq _ (by simp : (ComplexShape.down ℕ).Rel (n + 1) n),
    prevD_eq _ (by simp : (ComplexShape.down ℕ).Rel (n + 2) (n + 1))] at h
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, hz, map_zero, zero_add]
    using h.symm

/-- **Exactness of the alternating face map complex from normalized cycles.** The alternating face
map complex of a simplicial module is exact in degree `n + 1` exactly when every
`(n + 1)`-simplex all of whose faces vanish is a boundary. -/
theorem alternatingFaceMapComplex_exactAt_succ_iff :
    ((alternatingFaceMapComplex (ModuleCat R)).obj G).ExactAt (n + 1) ↔
      ∀ z : G _⦋n + 1⦌, (∀ i : Fin (n + 2), G.δ i z = 0) →
        ∃ y : G _⦋n + 2⦌,
          ((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 2) (n + 1) y = z := by
  rw [HomologicalComplex.exactAt_iff_range_eq_ker _
    ((ComplexShape.down ℕ).prev_eq' (by simp : (ComplexShape.down ℕ).Rel (n + 2) (n + 1)))
    (ChainComplex.next_nat_succ n)]
  constructor
  · intro h z hz
    have hz₀ : z ∈ LinearMap.ker
        (((alternatingFaceMapComplex (ModuleCat R)).obj G).d (n + 1) n).hom := by
      rw [LinearMap.mem_ker, alternatingFaceMapComplex_d_apply]
      simp [hz]
    rw [← h] at hz₀
    exact hz₀
  · intro h
    refine le_antisymm (LinearMap.range_le_ker_iff.2 ?_) fun z hz ↦ ?_
    · exact congr($(((alternatingFaceMapComplex (ModuleCat R)).obj G).d_comp_d
        (n + 2) (n + 1) n).hom)
    · -- `PInfty` is a chain map on `K[G]`, which is by definition the alternating face map
      -- complex.
      have hz' : K[G].d (n + 1) n z = 0 := hz
      obtain ⟨y, hy⟩ := h _ (δ_PInfty_f_apply_of_d_eq_zero G hz')
      obtain ⟨y', hy'⟩ := exists_d_add_eq_PInfty_f_apply G hz'
      refine ⟨y - y', ?_⟩
      rw [map_sub, hy]
      exact sub_eq_of_eq_add' hy'.symm

/-! ### The comparison with the homology of the normalized Moore complex -/

/-- The isomorphism `H_k(C(G)) ≃ H_k(N(G))`, the inverse of the map induced by the inclusion of the
normalized Moore complex, a homotopy equivalence. -/
def toNormalizedMooreComplexHomology (k : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat R)).obj G).homology k ≃ₗ[R]
      ((normalizedMooreComplex (ModuleCat R)).obj G).homology k :=
  ((homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := G)).toHomologyIso
    k).symm.toLinearEquiv

variable {G}

/-- The isomorphism `H_k(C(G)) ≃ H_k(N(G))` is inverse to the map induced by the inclusion
`N(G) ⟶ C(G)`. -/
lemma homologyMap_inclusionOfMooreComplexMap_toNormalizedMooreComplexHomology {k : ℕ}
    (x : ((alternatingFaceMapComplex (ModuleCat R)).obj G).homology k) :
    HomologicalComplex.homologyMap (inclusionOfMooreComplexMap G) k
      (toNormalizedMooreComplexHomology G k x) = x :=
  ((homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := G)).toHomologyIso
    k).toLinearEquiv.apply_symm_apply x

/-- The map induced on homology by the inclusion `N(G) ⟶ C(G)` is injective. -/
lemma homologyMap_inclusionOfMooreComplexMap_injective (k : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (inclusionOfMooreComplexMap G) k) :=
  ((homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := G)).toHomologyIso
    k).toLinearEquiv.injective

/-- The isomorphism `H_k(C(G)) ≃ H_k(N(G))` is natural in the simplicial module `G`. -/
lemma toNormalizedMooreComplexHomology_homologyMap {G' : SimplicialObject (ModuleCat.{u} R)}
    (f : G ⟶ G') {k : ℕ} (x : ((alternatingFaceMapComplex (ModuleCat R)).obj G).homology k) :
    toNormalizedMooreComplexHomology G' k
        (HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat R)).map f) k x) =
      HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat R)).map f) k
        (toNormalizedMooreComplexHomology G k x) := by
  have h : HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat R)).map f) k ≫
      HomologicalComplex.homologyMap (inclusionOfMooreComplexMap G') k =
        HomologicalComplex.homologyMap (inclusionOfMooreComplexMap G) k ≫
          HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat R)).map f) k := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · k)
      ((inclusionOfMooreComplex (ModuleCat R)).naturality f)
  apply homologyMap_inclusionOfMooreComplexMap_injective (G := G') k
  rw [homologyMap_inclusionOfMooreComplexMap_toNormalizedMooreComplexHomology,
    ← ModuleCat.comp_apply, h, ModuleCat.comp_apply,
    homologyMap_inclusionOfMooreComplexMap_toNormalizedMooreComplexHomology]

end CategoryTheory.SimplicialObject
