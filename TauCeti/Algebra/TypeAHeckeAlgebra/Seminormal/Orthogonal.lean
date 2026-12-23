/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Decomposition
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Form
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse

/-!
# Young's orthogonal form and unitary multiplicity-free decompositions

Let `q` be a nonzero real number and `Q = q ^ 2 > 0`. The seminormal form of a Young diagram `μ`
has positive weights `γ_U` (`TauCeti.TypeAHeckeAlgebra.seminormalGamma_pos`), so rescaling the
tableau coordinates by `√γ_U` (`TauCeti.TypeAHeckeAlgebra.seminormalOrthonormalEquiv`) carries the
seminormal form to the standard inner product of `EuclideanSpace ℝ (StandardYoungTableau μ)`.
Transporting the seminormal block `S^μ` of the split Hecke algebra along this rescaling gives
Young's orthogonal form (`TauCeti.TypeAHeckeAlgebra.seminormalOrthogonalBlockRep`), a unitary
representation in which every generator acts by a symmetric operator.

In a real inner product space on which the generators of `H_n(q)` act symmetrically, every element
and its reversal act as adjoints, so the central Young idempotents act by orthogonal projections
and their images are mutually orthogonal. Combined with the uniqueness of the invariant form of a
seminormal block (`TauCeti.TypeAHeckeAlgebra.forall_isSelfAdjoint_seminormalRep_T_iff`), which is
Schur's lemma in this setting, an injective equivariant copy of `S^μ` rescales to an isometric one.
Hence a finite-dimensional unitary representation whose Young summands have dimensions `f^μ` on a
set of shapes and `0` otherwise is unitarily equivalent to the orthogonal direct sum of the
corresponding blocks in Young's orthogonal form.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.seminormalOrthonormalEquiv`: the rescaling `v ↦ (√γ_U v_U)_U`.
* `TauCeti.TypeAHeckeAlgebra.seminormalOrthogonalBlockRep`: Young's orthogonal form of the block
  `S^μ`, on `EuclideanSpace ℝ (StandardYoungTableau μ)`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.isSymmetric_seminormalOrthogonalBlockRep_T`: the generators act
  symmetrically in Young's orthogonal form.
* `TauCeti.TypeAHeckeAlgebra.isSymmetric_seminormalCentralIdempotent` and
  `TauCeti.TypeAHeckeAlgebra.orthogonalFamily_range_seminormalCentralIdempotent`: in a unitary
  representation the central Young idempotents act by symmetric operators with mutually orthogonal
  images.
* `TauCeti.TypeAHeckeAlgebra.exists_linearIsometry_comp_seminormalOrthogonalBlockRep_eq_comp`: a
  block whose central idempotent acts nontrivially embeds isometrically and equivariantly.
* `TauCeti.TypeAHeckeAlgebra.exists_linearIsometryEquiv_pi_seminormalOrthogonalBlockRep`: the
  unitary multiplicity-free decomposition.

## References

* A. Young, *On quantitative substitutional analysis VI*, Proc. London Math. Soc. (2) 34 (1932),
  196–230, for the orthogonal form.
* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2, for the unitarity of the tableau representations at real parameters.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open scoped InnerProductSpace
open Module YoungDiagram

/-! ### The seminormal blocks and their invariant forms -/

section Field

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-- **The invariant forms of a seminormal block.** A bilinear form on the seminormal block of `μ`
makes every generator act self-adjointly exactly when it is a scalar multiple of the seminormal
form. -/
theorem forall_isSelfAdjoint_seminormalBlockRep_T_iff (μ : n.Partition)
    {B : LinearMap.BilinForm K (StandardYoungTableau (ofPartition μ) → K)} :
    (∀ i, B.IsSelfAdjoint (seminormalBlockRep hn μ (T q i))) ↔
      ∃ c : K, B = c • seminormalForm ((q : K) ^ 2) (ofPartition μ) := by
  rw [← forall_isSelfAdjoint_seminormalRep_T_iff
    (hμ := fun d hd hdμ => hn d hd (hdμ.le.trans_eq (card_ofPartition μ)))
    (fun d hd hdμ => hn d hd (hdμ.trans_eq (card_ofPartition μ)))]
  simp_rw [seminormalBlockRep_T]
  -- Casting to the block index and back preserves the value and bound by Fin structure eta.
  exact ⟨fun h j => h (Fin.cast (by rw [card_ofPartition]) j), fun h i => h _⟩

end Field

/-! ### Young's orthonormal rescaling -/

section Rescale

variable {Q : ℝ} (hQ : 0 < Q) (μ : YoungDiagram)

/-- **Young's orthonormal rescaling**: the linear equivalence `v ↦ (√γ_U v_U)_U` from the
functions on the standard tableaux of shape `μ` to the Euclidean space on them, with
`γ_U = seminormalGamma Q U` the weights of the seminormal form. It carries the seminormal form to
the inner product (`TauCeti.TypeAHeckeAlgebra.inner_seminormalOrthonormalEquiv`). -/
noncomputable def seminormalOrthonormalEquiv :
    (StandardYoungTableau μ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (StandardYoungTableau μ) :=
  (LinearEquiv.piCongrRight fun U => LinearEquiv.smulOfUnit
      (Units.mk0 (√(seminormalGamma Q U))
        (Real.sqrt_pos.mpr (seminormalGamma_pos hQ U)).ne')).trans
    (WithLp.linearEquiv 2 ℝ _).symm

@[simp]
theorem seminormalOrthonormalEquiv_apply (φ : StandardYoungTableau μ → ℝ)
    (U : StandardYoungTableau μ) :
    seminormalOrthonormalEquiv hQ μ φ U = √(seminormalGamma Q U) * φ U :=
  (rfl)

@[simp]
theorem seminormalOrthonormalEquiv_symm_apply
    (u : EuclideanSpace ℝ (StandardYoungTableau μ)) (U : StandardYoungTableau μ) :
    (seminormalOrthonormalEquiv hQ μ).symm u U = (√(seminormalGamma Q U))⁻¹ * u U :=
  (rfl)

/-- The orthonormal rescaling carries the seminormal form to the inner product. -/
theorem inner_seminormalOrthonormalEquiv (φ ψ : StandardYoungTableau μ → ℝ) :
    ⟪seminormalOrthonormalEquiv hQ μ φ, seminormalOrthonormalEquiv hQ μ ψ⟫_ℝ =
      seminormalForm Q μ φ ψ := by
  rw [seminormalForm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h := Real.mul_self_sqrt (seminormalGamma_pos hQ U).le
  simp only [seminormalOrthonormalEquiv_apply, RCLike.inner_apply, conj_trivial]
  linear_combination (φ U * ψ U) * h

end Rescale

/-! ### Young's orthogonal form -/

section Orthogonal

variable {q : ℝˣ} {n : ℕ} (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : ℝ) ^ 2) d ≠ 0)

/-- **Young's orthogonal form** of the seminormal block `S^μ` of the split Hecke algebra over `ℝ`:
the seminormal action transported along the orthonormal rescaling to the Euclidean space on the
standard tableaux of shape `μ`. Its generators act symmetrically
(`TauCeti.TypeAHeckeAlgebra.isSymmetric_seminormalOrthogonalBlockRep_T`). -/
noncomputable def seminormalOrthogonalBlockRep (μ : n.Partition) :
    TypeAHeckeAlgebra ℝ q n →ₐ[ℝ]
      Module.End ℝ (EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ))) :=
  ((seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition μ)).conjAlgEquiv
    ℝ).toAlgHom.comp (seminormalBlockRep hn μ)

/-- The orthonormal rescaling intertwines the seminormal block with Young's orthogonal form. -/
@[simp]
theorem seminormalOrthogonalBlockRep_seminormalOrthonormalEquiv (μ : n.Partition)
    (a : TypeAHeckeAlgebra ℝ q n) (φ : StandardYoungTableau (ofPartition μ) → ℝ) :
    seminormalOrthogonalBlockRep hn μ a
        (seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition μ) φ) =
      seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition μ)
        (seminormalBlockRep hn μ a φ) := by
  simp [seminormalOrthogonalBlockRep, LinearEquiv.conjAlgEquiv_apply]

/-- The inverse rescaling intertwines Young's orthogonal form with the seminormal block. -/
@[simp]
theorem seminormalOrthonormalEquiv_symm_seminormalOrthogonalBlockRep (μ : n.Partition)
    (a : TypeAHeckeAlgebra ℝ q n) (u : EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ))) :
    (seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition μ)).symm
        (seminormalOrthogonalBlockRep hn μ a u) =
      seminormalBlockRep hn μ a
        ((seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition μ)).symm u) := by
  simp [seminormalOrthogonalBlockRep, LinearEquiv.conjAlgEquiv_apply]

open Classical in
/-- A central Young idempotent acts in Young's orthogonal form of a block as the identity if the
shapes agree and as zero otherwise. -/
@[simp]
theorem seminormalOrthogonalBlockRep_seminormalCentralIdempotent (μ ν : n.Partition) :
    seminormalOrthogonalBlockRep hn ν (seminormalCentralIdempotent hn μ) =
      if μ = ν then 1 else 0 := by
  rw [seminormalOrthogonalBlockRep, AlgHom.comp_apply,
    seminormalBlockRep_seminormalCentralIdempotent]
  split_ifs <;> simp

/-- **Young's orthogonal form is unitary**: every generator acts by a symmetric operator. -/
theorem isSymmetric_seminormalOrthogonalBlockRep_T (μ : n.Partition) (i : Fin (n - 1)) :
    (seminormalOrthogonalBlockRep hn μ (T q i)).IsSymmetric := by
  intro u v
  set D := seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition μ)
  rw [← D.apply_symm_apply u, ← D.apply_symm_apply v,
    seminormalOrthogonalBlockRep_seminormalOrthonormalEquiv,
    seminormalOrthogonalBlockRep_seminormalOrthonormalEquiv, inner_seminormalOrthonormalEquiv,
    inner_seminormalOrthonormalEquiv, seminormalBlockRep_T]
  exact isSelfAdjoint_seminormalForm_seminormalRep_T _ _ _

end Orthogonal

/-! ### Unitary representations -/

section Unitary

variable {q : ℝˣ} {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : TypeAHeckeAlgebra ℝ q n →ₐ[ℝ] Module.End ℝ V} (hρ : ∀ i, (ρ (T q i)).IsSymmetric)

include hρ

/-- In a representation on a real inner product space whose generators act symmetrically, every
element and its reversal act as adjoints. -/
theorem inner_map_apply_eq_inner_apply_map_reverse (x : TypeAHeckeAlgebra ℝ q n) (u v : V) :
    ⟪ρ x u, v⟫_ℝ = ⟪u, ρ (reverse q x) v⟫_ℝ :=
  isAdjointPair_reverse_of_forall_isSelfAdjoint_T (B := innerₗ V) (fun i u v => hρ i u v) x u v

variable (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : ℝ) ^ 2) d ≠ 0)

/-- In a unitary representation, a central Young idempotent acts by a symmetric operator, hence
by an orthogonal projection. -/
theorem isSymmetric_seminormalCentralIdempotent (μ : n.Partition) :
    (ρ (seminormalCentralIdempotent hn μ)).IsSymmetric := fun u v => by
  rw [inner_map_apply_eq_inner_apply_map_reverse hρ, reverse_seminormalCentralIdempotent]

/-- In a unitary representation, the images of the central Young idempotents, the Young summands,
are mutually orthogonal. -/
theorem orthogonalFamily_range_seminormalCentralIdempotent :
    OrthogonalFamily ℝ
      (fun μ : n.Partition => LinearMap.range (ρ (seminormalCentralIdempotent hn μ)))
      fun μ => (LinearMap.range (ρ (seminormalCentralIdempotent hn μ))).subtypeₗᵢ := by
  rintro μ ν hμν ⟨_, hx⟩ ⟨_, hy⟩
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hy
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype]
  rw [isSymmetric_seminormalCentralIdempotent hρ hn]
  simp [← mul_apply_eq_comp, ← map_mul, seminormalCentralIdempotent_mul, hμν]

/-- **Isometric embedding of a block.** If the central Young idempotent `z_μ` does not act by zero
in a unitary representation `ρ` of the split Hecke algebra over `ℝ`, then Young's orthogonal form
of `S^μ` embeds in it by a linear isometry intertwining the two actions. -/
theorem exists_linearIsometry_comp_seminormalOrthogonalBlockRep_eq_comp (μ : n.Partition)
    (hμ : ρ (seminormalCentralIdempotent hn μ) ≠ 0) :
    ∃ j : EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ)) →ₗᵢ[ℝ] V,
      ∀ a, j.toLinearMap ∘ₗ seminormalOrthogonalBlockRep hn μ a = ρ a ∘ₗ j.toLinearMap := by
  obtain ⟨ι, hinj, hι⟩ := exists_injective_comp_seminormalBlockRep_eq_comp hn ρ μ hμ
  have hιa (a : TypeAHeckeAlgebra ℝ q n) (φ : StandardYoungTableau (ofPartition μ) → ℝ) :
      ι (seminormalBlockRep hn μ a φ) = ρ a (ι φ) :=
    LinearMap.congr_fun (hι a) φ
  -- The pullback of the inner product along `ι` is invariant, so it is a multiple of the
  -- seminormal form.
  obtain ⟨c, hc⟩ := (forall_isSelfAdjoint_seminormalBlockRep_T_iff hn μ
    (B := (innerₗ V).compl₁₂ ι ι)).mp fun i φ ψ => by
      simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, hιa]
      exact hρ i _ _
  have hcf (φ ψ : StandardYoungTableau (ofPartition μ) → ℝ) :
      ⟪ι φ, ι ψ⟫_ℝ = c * seminormalForm ((q : ℝ) ^ 2) (ofPartition μ) φ ψ := by
    simpa using LinearMap.congr_fun₂ hc φ ψ
  have hQ : 0 < (q : ℝ) ^ 2 := sq_pos_of_ne_zero q.ne_zero
  have hc0 : 0 < c := by
    have hφ : (Pi.single (StandardYoungTableau.rowSuperstandard (ofPartition μ)) 1 :
        StandardYoungTableau (ofPartition μ) → ℝ) ≠ 0 := by simp
    refine pos_of_mul_pos_left ?_ (seminormalForm_self_pos hQ hφ).le
    rw [← hcf]
    exact real_inner_self_pos.mpr ((map_ne_zero_iff ι hinj).mpr hφ)
  set D := seminormalOrthonormalEquiv hQ (ofPartition μ)
  let j := (√c)⁻¹ • (ι ∘ₗ D.symm.toLinearMap)
  have hj (u v : EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ))) :
      ⟪j u, j v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [← D.apply_symm_apply u, ← D.apply_symm_apply v, inner_seminormalOrthonormalEquiv]
    simp only [j, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, real_inner_smul_left, real_inner_smul_right, hcf]
    calc
      _ = ((√c) * (√c))⁻¹ * c *
          seminormalForm ((q : ℝ) ^ 2) (ofPartition μ) (D.symm u) (D.symm v) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hc0.le, inv_mul_cancel₀ hc0.ne', one_mul]
  refine ⟨j.isometryOfInner hj, fun a => LinearMap.ext fun u => ?_⟩
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearMap.coe_isometryOfInner,
    j, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, D,
    seminormalOrthonormalEquiv_symm_seminormalOrthogonalBlockRep, hιa, map_smul]

/-- **Unitary multiplicity-free decomposition.** Let `ρ` be a finite-dimensional representation of
the split Hecke algebra over `ℝ` on an inner product space, with symmetric generators, and `p` a
predicate on the partitions of `n`. If the image of every central Young idempotent `z_μ` has
dimension `f^μ` when `p μ` holds and is zero otherwise, then `ρ` is unitarily equivalent to the
orthogonal direct sum of Young's orthogonal forms of the blocks `S^μ` over the partitions with
`p μ`: there is a linear isometry equivalence from this sum to the carrier of `ρ` intertwining the
two actions. -/
theorem exists_linearIsometryEquiv_pi_seminormalOrthogonalBlockRep [FiniteDimensional ℝ V]
    (p : n.Partition → Prop) [DecidablePred p]
    (hp : ∀ μ, finrank ℝ (LinearMap.range (ρ (seminormalCentralIdempotent hn μ))) =
      if p μ then standardCount (ofPartition μ) else 0) :
    ∃ φ : PiLp 2 (fun μ : {μ // p μ} => EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ.val)))
        ≃ₗᵢ[ℝ] V,
      ∀ a w, φ (WithLp.toLp 2 fun μ => seminormalOrthogonalBlockRep hn μ.val a (w μ)) =
        ρ a (φ w) := by
  classical
  have hne (μ : {μ // p μ}) : ρ (seminormalCentralIdempotent hn μ.val) ≠ 0 :=
    seminormalCentralIdempotent_ne_zero_of_finrank_range hn ρ μ.val
      (by simpa only [ite_eq_left μ.property] using hp μ.val)
  choose j hj using fun μ : {μ // p μ} =>
    exists_linearIsometry_comp_seminormalOrthogonalBlockRep_eq_comp hρ hn μ.val (hne μ)
  have hja (μ : {μ // p μ}) (a : TypeAHeckeAlgebra ℝ q n) u :
      j μ (seminormalOrthogonalBlockRep hn μ.val a u) = ρ a (j μ u) :=
    LinearMap.congr_fun (hj μ a) u
  -- The isometric copies of distinct blocks are orthogonal.
  have hz (μ : {μ // p μ}) (u) :
      ρ (seminormalCentralIdempotent hn μ.val) (j μ u) = j μ u := by
    rw [← hja, seminormalOrthogonalBlockRep_seminormalCentralIdempotent, ite_eq_left rfl,
      one_apply_eq_self]
  have horth : OrthogonalFamily ℝ (fun μ : {μ // p μ} =>
      EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ.val))) j := by
    intro μ ν hμν u v
    exact orthogonalFamily_range_seminormalCentralIdempotent hρ hn
      (fun h => hμν (Subtype.ext h))
      ⟨_, LinearMap.mem_range.mpr ⟨_, hz μ u⟩⟩ ⟨_, LinearMap.mem_range.mpr ⟨_, hz ν v⟩⟩
  let ψ := LinearMap.lsum ℝ _ ℝ (fun μ => (j μ).toLinearMap) ∘ₗ
    (WithLp.linearEquiv 2 ℝ _).toLinearMap
  have hψ (w : PiLp 2 fun μ : {μ // p μ} =>
      EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ.val))) : ψ w = ∑ μ, j μ (w μ) := by
    simp [ψ]
  have hψi (w w') : ⟪ψ w, ψ w'⟫_ℝ = ⟪w, w'⟫_ℝ := by
    rw [hψ, hψ, horth.inner_sum, PiLp.inner_apply]
  have hfin : finrank ℝ (PiLp 2 fun μ : {μ // p μ} =>
      EuclideanSpace ℝ (StandardYoungTableau (ofPartition μ.val))) = finrank ℝ V := by
    obtain ⟨φ₀, -⟩ := exists_linearEquiv_pi_seminormalBlockRep hn ρ p hp
    exact ((WithLp.linearEquiv 2 ℝ _).trans ((LinearEquiv.piCongrRight fun μ : {μ // p μ} =>
      (seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero)
        (ofPartition μ.val)).symm).trans φ₀)).finrank_eq
  refine ⟨(ψ.isometryOfInner hψi).toLinearIsometryEquiv hfin, fun a w => ?_⟩
  simp only [LinearIsometry.coe_toLinearIsometryEquiv, LinearMap.coe_isometryOfInner, hψ, hja,
    map_sum]

end Unitary

end TauCeti.TypeAHeckeAlgebra
