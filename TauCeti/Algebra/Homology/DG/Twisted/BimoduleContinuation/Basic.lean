/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.Algebra.Homology.DG.Twisted.Equivalence

/-!
# Continuation cocycles through a bimodule

Let `mP` be a twisting cocycle on `(P, ind)` over a differential graded algebra `(𝒜, dA)` and `mQ`
a twisting cocycle on `(Q, indQ)` over another one, `(ℬ, dB)`. A **continuation cocycle through a
DG `(𝒜, ℬ)`-bimodule `N`** from `mP` to `mQ` is a matrix `ν x y ∈ N` of degree `indQ y - ind x`
with

`dN (ν x y) = Σ_z mP x z • ν z y + Σ_z (-1) ^ (ind x - indQ z - 1) • ν x z • mQ z y`,

the continuation equation of `TauCeti.ContinuationCocycle` with the products replaced by the two
actions on `N`. For `𝒜 = ℬ = N` it is a continuation cocycle. For a DG right module `ℳ` over `𝒜`,
such a matrix induces the map

`Ψ : ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩`, `Ψ (α ⊗ x) = Σ_y (α ⊗ ν x y) ⊗ y`,

from the twisted complex of `ℳ` over `mP` to the twisted complex of the DG right `ℬ`-module
`ℳ ⊗_𝒜 N` over `mQ` (`TauCeti.bimoduleContinuationMap`). It preserves the total degree and
commutes with the twisted differentials (`TauCeti.bimoduleContinuationMap_twistedDifferential`).

This is the form continuation takes when the two twisting cocycles live over different algebras.
For the chains `C_*(Ω_{x₀} X)` and `C_*(Ω_{x₁} X)` on the Moore loops at two points of a space, and
the chain bimodule `C_*(P_{x₀→x₁} X)` of the Moore paths between them, the target is the twisted
complex of the DG local system at `x₁` obtained from `ℳ` by changing the basepoint along the paths
(`TauCeti.DGLocalSystem.basepointChange`). A homotopy between two collapse maps that send the
critical points of a Morse function to `x₀` and to `x₁` gives such a cocycle, which compares the DG
Morse complexes at the two basepoints.

## Main definitions

* `TauCeti.bimoduleContinuationMap M N ν`: the map `ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩` of a matrix
  `ν : P → Q → N`.
* `TauCeti.BimoduleContinuationCocycle mP mQ N`: continuation cocycles through `N`.
* `TauCeti.BimoduleContinuationCocycle.reindex`: a continuation cocycle through `N`, relabelled
  along equivalences of generators which move both gradings by the same constant.
* `TauCeti.BimoduleContinuationCocycle.continuationHom`: the morphism of twisted complexes of a
  continuation cocycle through `N`.

## Main results

* `TauCeti.bimoduleContinuationMap_mem_twistedTotalGrading`: the map preserves the total degree.
* `TauCeti.bimoduleContinuationMap_twistedDifferential`: the map is a chain map.
* `TauCeti.BimoduleContinuationCocycle.sum_smul_ν`: the rows of a continuation cocycle through `N`
  form a chain map from `K_{mP}` to the twisted complex of `mQ` with coefficients in `N`.
* `TauCeti.BimoduleContinuationCocycle.differential_ν_eq_zero_of_eq`: without entries strictly
  increasing the index, the entries between generators of equal index are cycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 4 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.10.
-/

public section

open MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} {Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P]

/-! ### The map of a matrix with entries in a bimodule -/

section Map

variable {M : DGRightModuleCat.{uR, uA, uM} hA} (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB)

variable (M) in
/-- The map `ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩` of a matrix `ν : P → Q → N`, on the models `P → ℳ` and
`Q → ℳ ⊗_𝒜 N`: its `y`-component is `(Ψ f) y = Σ_x f x ⊗ ν x y`, so that on an elementary tensor
`Ψ (α ⊗ x) = Σ_y (α ⊗ ν x y) ⊗ y`, with no Koszul sign. -/
noncomputable def bimoduleContinuationMap (ν : P → Q → N) :
    (P → M) →ₗ[R] (Q → tensorBimoduleObj M N) where
  toFun f y := ∑ x, tmul R A (f x) (ν x y)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, add_tmul, Finset.sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, smul_tmul, RingHom.id_apply, Finset.smul_sum]

variable {N} (ν : P → Q → N)

theorem bimoduleContinuationMap_apply (f : P → M) (y : Q) :
    bimoduleContinuationMap M N ν f y = ∑ x, tmul R A (f x) (ν x y) :=
  (rfl)

/-- The `y`-component of the map of an elementary tensor `α ⊗ x` is `α ⊗ ν x y`. -/
@[simp]
theorem bimoduleContinuationMap_single_apply [DecidableEq P] (x : P) (α : M) (y : Q) :
    bimoduleContinuationMap M N ν (Pi.single x α) y = tmul R A α (ν x y) := by
  rw [bimoduleContinuationMap_apply, Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
    (by simp)]
  simp

/-- The map of a matrix with homogeneous entries of degree `indQ y - ind x` preserves the total
degree. -/
theorem bimoduleContinuationMap_mem_twistedTotalGrading
    (hν : ∀ x y, ν x y ∈ N.grading (indQ y - ind x)) {n : ℤ} {f : P → M}
    (hf : f ∈ twistedTotalGrading M.grading ind n) :
    bimoduleContinuationMap M N ν f ∈
      twistedTotalGrading (tensorBimoduleObj M N).grading indQ n := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [bimoduleContinuationMap_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have := tmul_mem_tensorBimoduleObj_grading (hf x) (hν x y)
  convert this using 2
  ring

variable [Fintype Q]

/-- The chain map property of `TauCeti.bimoduleContinuationMap` on a homogeneous elementary tensor
`α ⊗ x`. -/
private theorem bimoduleContinuationMap_twistedDifferential_single [DecidableEq P]
    (mP : P → P → A) (mQ : Q → Q → B) (hν : ∀ x y, ν x y ∈ N.grading (indQ y - ind x))
    (hc : ∀ x y, N.differential (ν x y) =
      ∑ z, mP x z • ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ z y) • ν x z))
    (x : P) {q : ℤ} {α : M} (hα : α ∈ M.grading q) :
    bimoduleContinuationMap M N ν (twistedDifferential mP M.grading M.differential
        (Pi.single x α)) =
      twistedDifferential mQ (tensorBimoduleObj M N).grading
        (tensorBimoduleObj M N).differential (bimoduleContinuationMap M N ν (Pi.single x α)) := by
  funext w
  -- Left-hand side: `Ψ` of `D_P (α ⊗ x) = dM α ⊗ x + (-1) ^ q Σ_z (α · mP x z) ⊗ z`.
  have hL : bimoduleContinuationMap M N ν
      (twistedDifferential mP M.grading M.differential (Pi.single x α)) w =
        tmul R A (M.differential α) (ν x w) +
          ∑ z, tmul R A (q.negOnePow • (op (mP x z) • α)) (ν z w) := by
    rw [twistedDifferential_single mP M.differential x hα, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply, bimoduleContinuationMap_single_apply]
    simp only [bimoduleContinuationMap_single_apply]
  -- Right-hand side: `D_Q` of `Ψ (α ⊗ x) = Σ_y (α ⊗ ν x y) ⊗ y`, through the Leibniz rule of the
  -- tensor product.
  have hR : twistedDifferential mQ (tensorBimoduleObj M N).grading
      (tensorBimoduleObj M N).differential (bimoduleContinuationMap M N ν (Pi.single x α)) w =
        (tmul R A (M.differential α) (ν x w) + q.negOnePow • tmul R A α (N.differential (ν x w))) +
          ∑ y, (q + (indQ y - ind x)).negOnePow • tmul R A α (op (mQ y w) • ν x y) := by
    rw [twistedDifferential_apply]
    simp only [bimoduleContinuationMap_single_apply]
    rw [tensorBimoduleObj_differential_tmul hα]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [koszulTwist_one_eq_negOnePow_smul (tmul_mem_tensorBimoduleObj_grading hα (hν x y)),
      smul_comm, smul_tmul_right]
  rw [hL, hR, hc x w, tmul_add, smul_add, add_assoc]
  congr 1
  -- The `mP` terms agree, by balancing the left action across the tensor.
  have h₁ : q.negOnePow • tmul R A α (∑ z, mP x z • ν z w) =
      ∑ z, tmul R A (q.negOnePow • (op (mP x z) • α)) (ν z w) := by
    rw [← mk_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mk_apply, ← balance, units_smul_tmul]
  -- The two `mQ` sums cancel through the sign identity
  -- `(-1) ^ q (-1) ^ (ind x - indQ z - 1) = -(-1) ^ (q + indQ z - ind x)`.
  have h₂ : q.negOnePow • tmul R A α
      (∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ z w) • ν x z)) +
      ∑ y, (q + (indQ y - ind x)).negOnePow • tmul R A α (op (mQ y w) • ν x y) = 0 := by
    rw [tmul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hsign : q.negOnePow * (ind x - indQ z - 1).negOnePow =
        -(q + (indQ z - ind x)).negOnePow := by
      rw [← Int.negOnePow_succ]
      exact negOnePow_mul_negOnePow_of_even ⟨ind x - indQ z - 1, by ring⟩
    rw [tmul_units_smul, smul_smul, hsign, Units.neg_smul, neg_add_cancel]
  rw [h₁, add_assoc, h₂, add_zero]


/-- **The map of a matrix satisfying the continuation equation through `N` is a chain map**: for a
matrix `ν` with homogeneous entries of degree `indQ y - ind x` which satisfies
`dN (ν x y) = Σ_z mP x z • ν z y + Σ_z (-1) ^ (ind x - indQ z - 1) • ν x z • mQ z y`, the map
`Ψ : ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩` satisfies `Ψ ∘ D_P = D_Q ∘ Ψ`. -/
theorem bimoduleContinuationMap_twistedDifferential (mP : P → P → A) (mQ : Q → Q → B)
    (hν : ∀ x y, ν x y ∈ N.grading (indQ y - ind x))
    (hc : ∀ x y, N.differential (ν x y) =
      ∑ z, mP x z • ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ z y) • ν x z))
    (f : P → M) :
    bimoduleContinuationMap M N ν (twistedDifferential mP M.grading M.differential f) =
      twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
        (bimoduleContinuationMap M N ν f) := by
  classical
  -- Reduce to a homogeneous elementary tensor `α ⊗ x`.
  have hlin : bimoduleContinuationMap M N ν ∘ₗ twistedDifferential mP M.grading M.differential =
      twistedDifferential mQ (tensorBimoduleObj M N).grading
        (tensorBimoduleObj M N).differential ∘ₗ bimoduleContinuationMap M N ν :=
    LinearMap.pi_ext_of_decomposition M.grading fun x q α hα ↦
      bimoduleContinuationMap_twistedDifferential_single ν mP mQ hν hc x hα
  exact LinearMap.congr_fun hlin f

end Map

/-! ### Continuation cocycles through a bimodule -/

variable [Fintype Q]

/-- A **continuation cocycle through the DG bimodule `N`** from the twisting cocycle `mP` over
`(𝒜, dA)` to the twisting cocycle `mQ` over `(ℬ, dB)`: a matrix `ν x y ∈ N` of degree
`indQ y - ind x` with
`dN (ν x y) = Σ_z mP x z • ν z y + Σ_z (-1) ^ (ind x - indQ z - 1) • ν x z • mQ z y`. -/
structure BimoduleContinuationCocycle (mP : TwistingCocycle 𝒜 dA P ind)
    (mQ : TwistingCocycle ℬ dB Q indQ) (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB) where
  /-- The entries of the continuation cocycle. -/
  ν : P → Q → N
  /-- The entry `ν x y` has cohomological degree `indQ y - ind x`. -/
  mem_graded : ∀ x y, ν x y ∈ N.grading (indQ y - ind x)
  /-- The continuation equation. -/
  continuation : ∀ x y, N.differential (ν x y) =
    ∑ z, mP.m x z • ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ.m z y) • ν x z)

namespace BimoduleContinuationCocycle

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

@[ext]
theorem ext {ν₁ ν₂ : BimoduleContinuationCocycle mP mQ N} (h : ∀ x y, ν₁.ν x y = ν₂.ν x y) :
    ν₁ = ν₂ := by
  obtain ⟨ν₁, _, _⟩ := ν₁
  obtain ⟨ν₂, _, _⟩ := ν₂
  obtain rfl : ν₁ = ν₂ := funext fun x ↦ funext fun y ↦ h x y
  rfl

/-- The row of a generator `x` of a continuation cocycle through `N` has the total degree `-ind x`
of the generator. -/
theorem ν_mem_twistedTotalGrading (ν : BimoduleContinuationCocycle mP mQ N) (x : P) :
    ν.ν x ∈ twistedTotalGrading N.grading indQ (-ind x) :=
  mem_twistedTotalGrading_iff.2 fun y ↦ by
    convert ν.mem_graded x y using 2
    ring

/-- **The rows of a continuation cocycle through `N` form a chain map** from the free module
`K_{mP}` to the twisted complex `Q → N` of `mQ`: the image `Σ_z mP x z • ν z` of the differential
of the generator `x` is the twisted differential of the row of `x`. -/
theorem sum_smul_ν (ν : BimoduleContinuationCocycle mP mQ N) (x : P) :
    ∑ z, mP.m x z • ν.ν z = twistedDifferential mQ.m N.grading N.differential (ν.ν x) := by
  funext y
  rw [twistedDifferential_apply, ν.continuation, Finset.sum_apply, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [Pi.smul_apply]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun z _ ↦ ?_)).symm
  rw [koszulTwist_one_eq_negOnePow_smul (ν.mem_graded x z), smul_comm (op (mQ.m z y)),
    Int.negOnePow_eq_neg_of_odd_sub (a := ind x - indQ z - 1) (b := indQ z - ind x)
      ⟨ind x - indQ z - 1, by ring⟩, Units.neg_smul, neg_add_cancel]

/-- **The entries of a continuation cocycle through `N` between generators of equal index are
cycles**, when `ν` has no entries strictly increasing the index: in the continuation equation, an
entry `mP x z` is nonzero only for `ind z < ind x`, where `ν z y` vanishes, and an entry `mQ z y`
only for `indQ z > indQ y`, where `ν x z` vanishes. -/
theorem differential_ν_eq_zero_of_eq (ν : BimoduleContinuationCocycle mP mQ N)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {x : P} {y : Q} (hxy : ind x = indQ y) :
    N.differential (ν.ν x y) = 0 := by
  rw [ν.continuation]
  have h₁ : ∑ z, mP.m x z • ν.ν z y = 0 := Finset.sum_eq_zero fun z _ ↦ by
    rcases lt_or_ge (ind z) (ind x) with hz | hz
    · rw [hν z y (hz.trans_eq hxy), smul_zero]
    · rw [mP.one_sided x z hz, zero_smul]
  have h₂ : ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ.m z y) • ν.ν x z) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by
      rcases le_or_gt (indQ z) (indQ y) with hz | hz
      · rw [mQ.one_sided z y hz, op_zero, zero_smul, smul_zero]
      · rw [hν x z (hxy.trans_lt hz), smul_zero, smul_zero]
  rw [h₁, h₂, add_zero]

section Reindex

variable {P' Q' : Type uP} [Fintype P'] [Fintype Q'] {ind' : P' → ℤ} {indQ' : Q' → ℤ}
  {mP' : TwistingCocycle 𝒜 dA P' ind'} {mQ' : TwistingCocycle ℬ dB Q' indQ'}

/-- **Reindexing a continuation cocycle through `N`.** Let `eP : P' ≃ P` and `eQ : Q' ≃ Q` identify
the generators of twisting cocycles `mP'` and `mQ'` with those of `mP` and `mQ`, carrying the
entries of `mP'` and `mQ'` to those of `mP` and `mQ`, and the gradings to those of `mP` and `mQ`
moved by the same constant `c`. Then the entries `ν (eP x) (eQ y)` of a continuation cocycle `ν`
through `N` from `mP` to `mQ` form a continuation cocycle through `N` from `mP'` to `mQ'`: the
degree conditions and the signs of the continuation equation involve the gradings only through
differences. -/
def reindex (ν : BimoduleContinuationCocycle mP mQ N) (eP : P' ≃ P) (eQ : Q' ≃ Q) (c : ℤ)
    (hind : ∀ x, ind' x = ind (eP x) + c) (hindQ : ∀ y, indQ' y = indQ (eQ y) + c)
    (hmP : ∀ x x', mP'.m x x' = mP.m (eP x) (eP x'))
    (hmQ : ∀ y y', mQ'.m y y' = mQ.m (eQ y) (eQ y')) :
    BimoduleContinuationCocycle mP' mQ' N where
  ν x y := ν.ν (eP x) (eQ y)
  mem_graded x y := by
    rw [hindQ, hind, add_sub_add_right_eq_sub]
    exact ν.mem_graded _ _
  continuation x y := by
    rw [ν.continuation]
    congr 1
    · exact (Fintype.sum_equiv eP _ _ fun z ↦ by rw [hmP]).symm
    · exact (Fintype.sum_equiv eQ _ _ fun z ↦ by
        rw [hmQ, hind, hindQ, add_sub_add_right_eq_sub]).symm

@[simp]
theorem reindex_ν (ν : BimoduleContinuationCocycle mP mQ N) (eP : P' ≃ P) (eQ : Q' ≃ Q) (c : ℤ)
    (hind : ∀ x, ind' x = ind (eP x) + c) (hindQ : ∀ y, indQ' y = indQ (eQ y) + c)
    (hmP : ∀ x x', mP'.m x x' = mP.m (eP x) (eP x'))
    (hmQ : ∀ y y', mQ'.m y y' = mQ.m (eQ y) (eQ y')) (x : P') (y : Q') :
    (ν.reindex eP eQ c hind hindQ hmP hmQ).ν x y = ν.ν (eP x) (eQ y) :=
  (rfl)

end Reindex

variable (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

/-- **The continuation map of a continuation cocycle through `N`**, as a morphism of cochain
complexes from the twisted complex of `ℳ` over `mP` to the twisted complex of `ℳ ⊗_𝒜 N` over
`mQ`. -/
noncomputable def continuationHom (ν : BimoduleContinuationCocycle mP mQ N) :
    mP.twistedCochainComplex M.differential M.isDGRightModule ⟶
      mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
        (tensorBimoduleObj M N).isDGRightModule where
  f n := ModuleCat.ofHom
    ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
        (tensorBimoduleObj M N).isDGRightModule n).symm.toLinearMap ∘ₗ
      (bimoduleContinuationMap M N ν.ν).restrict
        (fun _ hf ↦ bimoduleContinuationMap_mem_twistedTotalGrading ν.ν ν.mem_graded hf) ∘ₗ
      (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n).toLinearMap)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    refine (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
      (tensorBimoduleObj M N).isDGRightModule (i + 1)).injective (Subtype.ext ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      twistedCochainComplexXEquiv_d, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.restrict_apply]
    exact (bimoduleContinuationMap_twistedDifferential ν.ν mP.m mQ.m ν.mem_graded ν.continuation
      _).symm

/-- Under the identifications of the terms of the twisted complexes with functions on the
generators, the continuation morphism is the continuation map. -/
@[simp]
theorem continuationHom_f_apply (ν : BimoduleContinuationCocycle mP mQ N) (n : ℤ)
    (f : (mP.twistedCochainComplex M.differential M.isDGRightModule).X n) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
        (tensorBimoduleObj M N).isDGRightModule n (((ν.continuationHom M).f n).hom f) :
          Q → tensorBimoduleObj M N) =
      bimoduleContinuationMap M N ν.ν
        (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n f) := by
  simp [continuationHom]

end BimoduleContinuationCocycle

end TauCeti
