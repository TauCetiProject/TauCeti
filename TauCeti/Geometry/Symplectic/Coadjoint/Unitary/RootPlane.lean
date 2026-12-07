/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height
public import TauCeti.Algebra.Lie.Unitary.Killing
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary
public import TauCeti.GroupTheory.Perm.Parabolic
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The root-plane decomposition of `𝔲(n)` and the Morse indices of heights

Give the Lie algebra `𝔲(n)` of skew-Hermitian matrices its invariant inner product
`B(X, Y) = Re tr(X Yᴴ)` (`LieSubalgebra.reTraceForm`, invariant by
`TauCeti.lieInvariant_reTraceForm_unitaryLieAlgebra`), and let `𝔱 = {i diag(θ)}` be the Lie algebra
of the diagonal torus (`TauCeti.unitaryTorusLieSubspace`). On `𝔱` the form `B` is the dot product of
the angular coordinates, and it identifies `i diag(s)` with the covector `⟨diag(s), ·⟩` of the trace
pairing `⟨H, X⟩ = -i tr(H X)` (`TauCeti.reTraceForm_unitaryTorusLieMap`). So the adjoint orbit of
`i diag(s)` is the coadjoint orbit through `⟨diag(s), ·⟩` studied in
`TauCeti.Geometry.Symplectic.Coadjoint.Unitary`, and the height `B(·, X)` is the pairing of that
orbit with `X`.

The torus rotates the root vectors `z E_(j k) - conj z E_(k j)` (`TauCeti.unitaryRootVector`):

`⁅i diag(θ), z E_(j k) - conj z E_(k j)⁆ = (θ_j - θ_k) (i z E_(j k) - conj (i z) E_(k j))`

(`TauCeti.lie_unitaryTorusLieMap_unitaryRootVector`). Hence, for `j ≠ k`, the plane of these root
vectors is a root plane of `𝔱` (`TauCeti.IsRootPlane`), with root `α_(j k)(i diag(θ)) = θ_j - θ_k`
(`TauCeti.unitaryRoot`) and rotation `z ↦ i z`, the restriction of `ad (i E_(j j))`
(`TauCeti.unitaryRootRotation`, `TauCeti.isRootPlane_unitaryRootVector`). Distinct root planes are
`B`-orthogonal, and every skew-Hermitian matrix is its diagonal part plus the root vectors of its
entries above the diagonal (`TauCeti.unitaryTorusLieMap_add_sum_unitaryRootVector`). So, for any
linear order of the indices, `𝔱` and the planes of the positive roots `e_j - e_k`, `j < k`, form a
root-plane decomposition of `𝔲(n)` (`TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`).

The Hessian computations of `TauCeti.Algebra.Lie.Coadjoint.Height` then apply. For `p = i diag(s)`
and `X = i diag(x)`:

* the Morse index at `p` of the height of `X` on the orbit of `p` is
  `2 #{j < k | (s_j - s_k) (x_j - x_k) > 0}`
  (`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap`);
* the critical point `p` is nondegenerate, that is, the kernel of the Hessian is the centralizer of
  `p`, exactly when `x_j ≠ x_k` for every pair with `s_j ≠ s_k`
  (`TauCeti.ker_heightHessian_unitaryTorusLieMap_eq_ker_ad_iff`);
* for strictly antitone `μ` and `x`, the Morse index at the torus point `i diag(μ ∘ σ)` of the full
  flag manifold through `i diag(μ)` is twice the number of pairs `j < k` that `σ` keeps in order,
  the pairs that are not inversions of `σ`
  (`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm`);
* for antitone `μ`, possibly on a wall of the Weyl chamber, the Weyl translates
  `w · μ = i diag(μ ∘ w⁻¹)` correspond to the cosets of the stabilizer `W_μ` of `μ`, the standard
  parabolic subgroup of the simple reflections fixing `μ`
  (`TauCeti.parabolic_levelParabolicSet_eq_fiberSubgroup`), and each coset has exactly one minimal
  representative `w`. For strictly antitone `x`, at `w · μ` the Morse index is
  `dim O_μ - 2 ℓ(w)`, with `ℓ` the Coxeter length
  (`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_add_two_mul_length`),
  and for strictly monotone `x` it is `2 ℓ(w)`
  (`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_of_strictMono`). Only
  the roots not vanishing on `μ` contribute, so these are the length formulas on `W / W_μ`, not the
  full-flag formula.

Two examples check the formulas: on the projective space `ℂP^(n-1)`, the orbit through `i E_(j j)`
on a wall of the Weyl chamber, the indices are `2 (n - 1 - j)`, twice the number of pairs inverted
by `E_j` (`TauCeti.card_filter_lt_and_single_lt`,
`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_single`), and on the full flag
manifold of `U(3)` they are `6, 4, 4, 2, 2, 0`
(`TauCeti.map_sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_fin_three`), as the Poincaré
polynomial `1 + 2 t² + 2 t⁴ + t⁶` requires.

The indices are those of the Hessian pulled back to `𝔲(n)` along the orbit derivative
`A ↦ ⁅A, p⁆`; `TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel` descends it to the tangent model
`𝔲(n) ⧸ 𝔲(n)_ν` of the orbit with the same indices.

## Main results

* `TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`: the root-plane decomposition of `𝔲(n)`.
* `TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap`: the Morse index of a height at
  a torus point.
* `TauCeti.ker_heightHessian_unitaryTorusLieMap_eq_ker_ad_iff`: nondegeneracy.
* `TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm`: the Morse indices on
  the full flag manifold.
* `TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_add_two_mul_length`,
  `TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_of_strictMono`: the
  length formulas for the Morse indices on any coadjoint orbit through the closed Weyl chamber.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits and their height functions).
-/

public section

noncomputable section

open Matrix Module Complex ComplexConjugate Finset LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The trace form on the torus and on the root vectors -/

/-- **The trace form identifies `i diag(s)` with the covector `⟨diag(s), ·⟩`**: for the trace
pairing `⟨H, X⟩ = -i tr(H X)` of `𝔲(n)*` with the Hermitian matrices, `Re tr(i diag(s) Xᴴ)` is
`⟨diag(s), X⟩`. -/
theorem reTraceForm_unitaryTorusLieMap (s : ι → ℝ) :
    (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieMap ι s) = unitaryTorusDualInclusion ι s := by
  ext X
  rw [unitaryTorusDualInclusion_apply_apply, LieSubalgebra.reTraceForm_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [diagonal_apply_ne _ (Ne.symm hb)])
    (by simp)]
  simp [diagonal_apply_eq]

/-- **The trace form on the Lie algebra of the diagonal torus** is the dot product of the angular
coordinates: `Re tr(i diag(θ) (i diag(φ))ᴴ) = θ ⬝ᵥ φ`. -/
theorem reTraceForm_unitaryTorusLieMap_unitaryTorusLieMap (θ φ : ι → ℝ) :
    (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieMap ι θ) (unitaryTorusLieMap ι φ) =
      θ ⬝ᵥ φ := by
  simp [reTraceForm_unitaryTorusLieMap, unitaryTorusDualInclusion_apply_apply, dotProduct]

/-- **The diagonal torus rotates the root vectors**: `⁅i diag(θ), z E_(j k) - conj z E_(k j)⁆` is
`θ_j - θ_k` times the root vector of `i z`. -/
@[simp]
theorem lie_unitaryTorusLieMap_unitaryRootVector (θ : ι → ℝ) (j k : ι) (z : ℂ) :
    ⁅unitaryTorusLieMap ι θ, unitaryRootVector j k z⁆ =
      (θ j - θ k) • unitaryRootVector j k (I * z) := by
  refine Subtype.ext ?_
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, coe_unitaryTorusLieMap_apply,
    SetLike.val_smul, coe_unitaryRootVector_apply, Matrix.mul_sub, Matrix.sub_mul,
    diagonal_mul_single, single_mul_diagonal, smul_sub, smul_single]
  have hsub (a b : ι) (c d : ℂ) : single a b c - single a b d = single a b (c - d) :=
    (map_sub (singleAddMonoidHom a b) c d).symm
  rw [sub_sub_sub_comm, hsub, hsub]
  congr 2 <;> simp only [Complex.real_smul, ofReal_sub, map_mul, conj_I] <;> ring

/-- The root plane of a pair `j ≠ k` is two-dimensional. -/
theorem finrank_range_unitaryRootVector {j k : ι} (hjk : j ≠ k) :
    finrank ℝ (LinearMap.range (unitaryRootVector j k)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (unitaryRootVector_injective hjk),
    Complex.finrank_real_complex]

/-- **Distinct root planes are orthogonal**: the root vectors of `(j, k)` and `(l, m)` are
orthogonal for the trace form unless `(j, k)` is `(l, m)` or `(m, l)`. -/
theorem reTraceForm_unitaryRootVector_unitaryRootVector {j k l m : ι} (h₁ : ¬(j = l ∧ k = m))
    (h₂ : ¬(j = m ∧ k = l)) (z w : ℂ) :
    (unitaryLieAlgebra ι).reTraceForm (unitaryRootVector j k z) (unitaryRootVector l m w) = 0 := by
  rw [LieSubalgebra.reTraceForm_apply_eq_sum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  -- The two root vectors have disjoint supports `{(j, k), (k, j)}` and `{(l, m), (m, l)}`.
  by_cases hx : (j = a ∧ k = b) ∨ (k = a ∧ j = b)
  · have hy : ¬(l = a ∧ m = b) ∧ ¬(m = a ∧ l = b) := by
      constructor <;> rintro ⟨rfl, rfl⟩ <;> rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    simp [coe_unitaryRootVector_apply_apply, hy.1, hy.2]
  · rw [not_or] at hx
    simp [coe_unitaryRootVector_apply_apply, hx.1, hx.2]

/-- **The decomposition of `𝔲(n)` into the torus and the root vectors.** With respect to a linear
order of the indices, every skew-Hermitian `X` is `i diag(Im X₁₁, …, Im Xₙₙ)` plus the sum of the
root vectors of its entries `X_(j k)` above the diagonal. -/
theorem unitaryTorusLieMap_add_sum_unitaryRootVector [LinearOrder ι] (X : unitaryLieAlgebra ι) :
    unitaryTorusLieMap ι (fun a ↦ ((X : Matrix ι ι ℂ) a a).im) +
        ∑ p : {p : ι × ι // p.1 < p.2},
          unitaryRootVector p.val.1 p.val.2 ((X : Matrix ι ι ℂ) p.val.1 p.val.2) = X := by
  refine Subtype.ext ?_
  ext a b
  simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, Matrix.add_apply,
    Matrix.sum_apply, coe_unitaryTorusLieMap_apply, coe_unitaryRootVector_apply_apply,
    Finset.sum_sub_distrib]
  -- The pair `p` contributes to the entry `(a, b)` exactly when `p = (a, b)` or `p = (b, a)`.
  have hne {c d : ι} (hcd : ¬c < d) (z : {p : ι × ι // p.1 < p.2} → ℂ) :
      ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.1 = c ∧ p.val.2 = d then z p else 0) = 0 :=
    Fintype.sum_eq_zero _ fun p ↦ ite_eq_right_iff.mpr fun h ↦ (hcd (h.1 ▸ h.2 ▸ p.property)).elim
  have heq {c d : ι} (hcd : c < d) (z : {p : ι × ι // p.1 < p.2} → ℂ) :
      ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.1 = c ∧ p.val.2 = d then z p else 0) =
        z ⟨(c, d), hcd⟩ := by
    rw [Fintype.sum_eq_single ⟨(c, d), hcd⟩ fun p hp ↦ ite_eq_right_iff.mpr fun h ↦
      (hp (Subtype.ext (Prod.ext h.1 h.2))).elim]
    simp
  have hswap (c d : ι) (z : {p : ι × ι // p.1 < p.2} → ℂ) :
      ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.2 = c ∧ p.val.1 = d then z p else 0) =
        ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.1 = d ∧ p.val.2 = c then z p else 0) :=
    Fintype.sum_congr _ _ fun p ↦ by simp only [and_comm]
  rw [hswap]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [heq hab, hne hab.not_gt]
    simp [diagonal_apply_ne _ hab.ne]
  · rw [hne (lt_irrefl a), hne (lt_irrefl a)]
    apply Complex.ext <;> simp
  · rw [hne hab.not_gt, heq hab]
    simp [diagonal_apply_ne _ hab.ne', coe_unitaryLieAlgebra_apply_swap X b a]

/-! ### The roots and root planes -/

variable (ι) in
/-- The Lie algebra `𝔱 = {i diag(θ)}` of the diagonal torus of `U(n)`. -/
abbrev unitaryTorusLieSubspace : Submodule ℝ (unitaryLieAlgebra ι) :=
  LinearMap.range (unitaryTorusLieMap ι)

/-- The **root** `α_(j k)` of `𝔲(n)` on the Lie algebra of the diagonal torus,
`α_(j k)(i diag(θ)) = θ_j - θ_k` (`TauCeti.unitaryRoot_mk`): the trace form paired
with the coroot direction `i (E_(j j) - E_(k k))`. -/
def unitaryRoot (j k : ι) : Dual ℝ (unitaryTorusLieSubspace ι) :=
  ((unitaryLieAlgebra ι).reTraceForm
    (unitaryTorusLieMap ι (Pi.single j 1 - Pi.single k 1))).domRestrict _

@[simp]
theorem unitaryRoot_mk (j k : ι) (θ : ι → ℝ)
    (h : unitaryTorusLieMap ι θ ∈ unitaryTorusLieSubspace ι) :
    unitaryRoot j k ⟨unitaryTorusLieMap ι θ, h⟩ = θ j - θ k := by
  simp [unitaryRoot, Pi.single_apply]

/-- The torus element `i E_(j j)` preserves the root plane of `(j, k)`. -/
private theorem lie_mem_range_unitaryRootVector (j k : ι) {v : unitaryLieAlgebra ι}
    (hv : v ∈ LinearMap.range (unitaryRootVector j k)) :
    ⁅unitaryTorusLieMap ι (Pi.single j 1), v⁆ ∈ LinearMap.range (unitaryRootVector j k) := by
  obtain ⟨z, rfl⟩ := hv
  rw [lie_unitaryTorusLieMap_unitaryRootVector, ← map_smul]
  exact LinearMap.mem_range_self _ _

/-- The **rotation** `J_(j k) = ad (i E_(j j))` of the root plane of `(j, k)`: for `j ≠ k` it sends
the root vector of `z` to the root vector of `i z` (`TauCeti.unitaryRootRotation_mk`). -/
def unitaryRootRotation (j k : ι) : Module.End ℝ (LinearMap.range (unitaryRootVector j k)) :=
  (ad ℝ (unitaryLieAlgebra ι) (unitaryTorusLieMap ι (Pi.single j 1))).restrict
    fun _ ↦ lie_mem_range_unitaryRootVector j k

@[simp]
theorem coe_unitaryRootRotation_apply (j k : ι) (v : LinearMap.range (unitaryRootVector j k)) :
    (unitaryRootRotation j k v : unitaryLieAlgebra ι) =
      ⁅unitaryTorusLieMap ι (Pi.single j 1), (v : unitaryLieAlgebra ι)⁆ :=
  (rfl)

/-- For `j ≠ k` the rotation `J_(j k)` multiplies the parameter of a root vector by `i`. -/
theorem unitaryRootRotation_mk {j k : ι} (hjk : j ≠ k) (z : ℂ)
    (h : unitaryRootVector j k z ∈ LinearMap.range (unitaryRootVector j k)) :
    unitaryRootRotation j k ⟨unitaryRootVector j k z, h⟩ =
      ⟨unitaryRootVector j k (I * z), LinearMap.mem_range_self _ _⟩ :=
  Subtype.ext (by simp [Ne.symm hjk])

/-- **The root plane of a pair `j ≠ k`.** For the trace form, the plane of the root vectors
`z E_(j k) - conj z E_(k j)` is a root plane of the Lie algebra of the diagonal torus, with root
`α_(j k)(i diag(θ)) = θ_j - θ_k` and rotation `z ↦ i z`. -/
theorem isRootPlane_unitaryRootVector {j k : ι} (hjk : j ≠ k) :
    IsRootPlane (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieSubspace ι) (unitaryRoot j k)
      (LinearMap.range (unitaryRootVector j k)) (unitaryRootRotation j k) where
  apply_apply v := by
    obtain ⟨_, hv⟩ := v
    obtain ⟨z, rfl⟩ := id hv
    rw [unitaryRootRotation_mk hjk, unitaryRootRotation_mk hjk]
    exact Subtype.ext (by simp [← mul_assoc])
  apply_left _ _ := lieInvariant_reTraceForm_unitaryLieAlgebra _ _ _
  lie_apply H v := by
    obtain ⟨_, hH⟩ := H
    obtain ⟨θ, rfl⟩ := id hH
    obtain ⟨_, hv⟩ := v
    obtain ⟨z, rfl⟩ := id hv
    rw [unitaryRoot_mk, unitaryRootRotation_mk hjk, lie_unitaryTorusLieMap_unitaryRootVector]

/-! ### The root-plane decomposition and the Morse indices of heights -/

section LinearOrder

variable [LinearOrder ι]

/-- **The root-plane decomposition of `𝔲(n)`.** For the trace form `Re tr(X Yᴴ)` and a linear order
of the indices, the Lie algebra of the diagonal torus and the root planes of the pairs `j < k`,
with roots `α_(j k)(i diag(θ)) = θ_j - θ_k` and rotations `z ↦ i z`, form a root-plane
decomposition of `𝔲(n)`. -/
theorem isRootPlaneDecomposition_unitaryLieAlgebra :
    IsRootPlaneDecomposition (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieSubspace ι)
      (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryRoot p.val.1 p.val.2)
      (fun p ↦ LinearMap.range (unitaryRootVector p.val.1 p.val.2))
      (fun p ↦ unitaryRootRotation p.val.1 p.val.2) where
  isRootPlane p := isRootPlane_unitaryRootVector p.property.ne
  le_orthogonal {p q} hpq := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨z, rfl⟩
    refine reTraceForm_unitaryRootVector_unitaryRootVector (fun h ↦ hpq (Subtype.ext ?_))
      (fun h ↦ ?_) z w
    · exact Prod.ext h.1 h.2
    · exact (h.2 ▸ h.1 ▸ p.property).not_gt q.property
  pos _ _ _ hv0 := (unitaryLieAlgebra ι).posDef_reTraceForm _ hv0
  lie_eq_zero := by
    rintro _ _ ⟨θ, rfl⟩ ⟨φ, rfl⟩
    exact lie_unitaryTorusLieMap_unitaryTorusLieMap θ φ
  sup_eq_top := eq_top_iff.mpr fun X _ ↦ Submodule.mem_sup.mpr
    ⟨_, LinearMap.mem_range_self _ _, _, Submodule.sum_mem _ fun p _ ↦
      Submodule.mem_iSup_of_mem p (LinearMap.mem_range_self _ _),
      unitaryTorusLieMap_add_sum_unitaryRootVector X⟩

/-- **The Morse index of a height on a coadjoint orbit of `U(n)`.** For `p = i diag(s)` and
`X = i diag(x)`, the negative index of the Hessian `h_(p,X)(A, C) = -Re tr(⁅A, p⁆ ⁅C, X⁆ᴴ)` of the
height `⟨·, X⟩` at `p` on the orbit of `p` is twice the number of positive roots
`α_(j k) = e_j - e_k`, `j < k`, with `α_(j k)(p) α_(j k)(X) > 0`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap (s x : ι → ℝ) :
    sigNeg ((unitaryLieAlgebra ι).reTraceForm.heightHessian (unitaryTorusLieMap ι s)
        (unitaryTorusLieMap ι x)).toQuadraticMap =
      2 * #{p : {p : ι × ι // p.1 < p.2} |
        0 < (s p.val.1 - s p.val.2) * (x p.val.1 - x p.val.2)} := by
  have h :=
    isRootPlaneDecomposition_unitaryLieAlgebra.sigNeg_toQuadraticMap_heightHessian_eq_two_mul_card
    (fun p ↦ finrank_range_unitaryRootVector p.property.ne) ⟨_, LinearMap.mem_range_self _ s⟩
    ⟨_, LinearMap.mem_range_self _ x⟩
  simpa only [unitaryRoot_mk] using h

/-- **The Morse indices of a regular height on the full flag manifold of `U(n)`.** Let `μ` and `x`
be strictly antitone, so that `X = i diag(x)` is regular and `i diag(μ)` lies in the same open
Weyl chamber. At the point `i diag(μ ∘ σ)` of the orbit of `i diag(μ)`, the Morse index of the
height of `X` is twice the number of pairs `j < k` kept in order by `σ`: this is
`dim - 2 ℓ(σ)`, where `dim = n (n - 1)` and `ℓ(σ)` is the number of inversions of `σ`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm {μ x : ι → ℝ}
    (hμ : StrictAnti μ) (hx : StrictAnti x) (σ : Equiv.Perm ι) :
    sigNeg ((unitaryLieAlgebra ι).reTraceForm.heightHessian (unitaryTorusLieMap ι (μ ∘ σ))
        (unitaryTorusLieMap ι x)).toQuadraticMap =
      2 * #{p : {p : ι × ι // p.1 < p.2} | σ p.val.1 < σ p.val.2} := by
  rw [sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap]
  congr 2
  refine Finset.filter_congr fun p _ ↦ ?_
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr (hx p.property)), sub_pos, Function.comp_apply,
    Function.comp_apply, hμ.lt_iff_gt]

omit [DecidableEq ι] in
/-- Reindexing the positive roots by a permutation `w`: the roots `e_j - e_k`, `j < k`, positive on
`(s ∘ w⁻¹, x)` correspond to the pairs `(a, b) = (w⁻¹ j, w⁻¹ k)` kept in order by `w`. -/
private theorem card_filter_mul_pos_comp_inv (s x : ι → ℝ) (w : Equiv.Perm ι) :
    #{p : {p : ι × ι // p.1 < p.2} |
        0 < ((s ∘ ⇑w⁻¹) p.val.1 - (s ∘ ⇑w⁻¹) p.val.2) * (x p.val.1 - x p.val.2)} =
      #{p : ι × ι | w p.1 < w p.2 ∧ 0 < (s p.1 - s p.2) * (x (w p.1) - x (w p.2))} := by
  refine Finset.card_bij' (fun q _ ↦ (w⁻¹ q.val.1, w⁻¹ q.val.2))
    (fun p hp ↦ ⟨(w p.1, w p.2), (Finset.mem_filter.mp hp).2.1⟩) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    (fun q _ ↦ by simp) (fun p _ ↦ by simp)
  · rw [Finset.mem_filter] at hq ⊢
    simpa using ⟨q.property, hq.2⟩
  · rw [Finset.mem_filter] at hp ⊢
    simpa using hp.2.2

/-- A minimal coset representative for the level indices of `μ` is one for those of the
order dual `OrderDual.toDual ∘ μ`, whose level sets are the same. -/
private theorem isMinimalCosetRep_levelParabolicSet_toDual {n : ℕ} {μ : Fin n → ℝ}
    {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) w) :
    (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet (⇑OrderDual.toDual ∘ μ)) w := by
  rwa [levelParabolicSet_comp OrderDual.toDual.injective]

/-- **The length formula for the Morse indices of a positive regular height on a coadjoint orbit
of `U(n)`.** Let `μ` be antitone, so that `i diag(μ)` lies in the closed positive Weyl chamber,
possibly on a wall, and let `x` be strictly antitone, so that `X = i diag(x)` lies in the open
positive chamber. Let `w` be a minimal coset representative for the stabilizer `W_μ` of `μ`, the
parabolic subgroup generated by the simple reflections fixing `μ`. At the torus point
`w · μ = i diag(μ ∘ w⁻¹)` of the orbit of `i diag(μ)`, the Morse index of the height of `X` is
`dim O_μ - 2 ℓ(w)`, stated as `index + 2 ℓ(w) = dim O_μ` with `dim O_μ` the dimension of the
tangent model `𝔲(n) ⧸ 𝔲(n)_ν` at `ν = ⟨diag(μ), ·⟩`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_add_two_mul_length
    {n : ℕ} {μ x : Fin n → ℝ} (hμ : Antitone μ) (hx : StrictAnti x) {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) w) :
    sigNeg ((unitaryLieAlgebra (Fin n)).reTraceForm.heightHessian
        (unitaryTorusLieMap (Fin n) (μ ∘ ⇑w⁻¹)) (unitaryTorusLieMap (Fin n) x)).toQuadraticMap +
        2 * (permCoxeterSystem n).length w =
      finrank ℝ (unitaryLieAlgebra (Fin n) ⧸
        (lieAnnihilator ℝ (unitaryLieAlgebra (Fin n))
          (unitaryTorusDualInclusion (Fin n) μ)).toSubmodule) := by
  have h := card_filter_lt_and_lt_add_permCoxeterSystem_length hμ.dual_right
    (isMinimalCosetRep_levelParabolicSet_toDual hw)
  simp only [Function.comp_apply, OrderDual.toDual_lt_toDual] at h
  -- Since `x` is strictly antitone, `w a < w b` makes `x (w a) - x (w b)` positive.
  have hA : #{p : Fin n × Fin n | w p.1 < w p.2 ∧ 0 < (μ p.1 - μ p.2) * (x (w p.1) - x (w p.2))} =
      #{p : Fin n × Fin n | μ p.2 < μ p.1 ∧ w p.1 < w p.2} := by
    refine congrArg Finset.card (Finset.filter_congr fun p _ ↦
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, ?_⟩⟩)
    · rwa [mul_pos_iff_of_pos_right (sub_pos.mpr (hx h₁)), sub_pos] at h₂
    · rwa [mul_pos_iff_of_pos_right (sub_pos.mpr (hx h₂)), sub_pos]
  rw [sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap, card_filter_mul_pos_comp_inv, hA,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_eq_two_mul, Fintype.card_subtype,
    ← h, mul_add]

/-- **The Morse indices of a negative regular height on a coadjoint orbit of `U(n)`.** Let `μ` be
antitone and let `x` be strictly monotone, so that `X = i diag(x)` lies in the open negative Weyl
chamber. For a minimal coset representative `w` of the stabilizer `W_μ` of `μ`, the Morse index of
the height of `X` at the torus point `w · μ = i diag(μ ∘ w⁻¹)` of the orbit of `i diag(μ)` is
`2 ℓ(w)`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_of_strictMono {n : ℕ}
    {μ x : Fin n → ℝ} (hμ : Antitone μ) (hx : StrictMono x) {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) w) :
    sigNeg ((unitaryLieAlgebra (Fin n)).reTraceForm.heightHessian
        (unitaryTorusLieMap (Fin n) (μ ∘ ⇑w⁻¹)) (unitaryTorusLieMap (Fin n) x)).toQuadraticMap =
      2 * (permCoxeterSystem n).length w := by
  -- Since `x` is strictly monotone, `w a < w b` makes `x (w a) - x (w b)` negative; the pairs
  -- counted are the transposes of the inversions of `w`.
  have hB : #{p : Fin n × Fin n | w p.1 < w p.2 ∧ 0 < (μ p.1 - μ p.2) * (x (w p.1) - x (w p.2))} =
      #{p : Fin n × Fin n | w p.1 < w p.2 ∧ μ p.1 < μ p.2} :=
    congrArg Finset.card (Finset.filter_congr fun p _ ↦ and_congr_right fun h ↦ by
      rw [← neg_mul_neg, neg_sub, neg_sub, mul_pos_iff_of_pos_right (sub_pos.mpr (hx h)), sub_pos])
  rw [permCoxeterSystem_length_eq_card_of_isMinimalCosetRep_levelParabolicSet hμ.dual_right
      (isMinimalCosetRep_levelParabolicSet_toDual hw),
    sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap, card_filter_mul_pos_comp_inv, hB]
  exact congrArg (2 * ·) (Finset.card_equiv (Equiv.prodComm _ _) fun p ↦ by simp [and_comm])

end LinearOrder

/-- **Nondegenerate critical points of heights on the coadjoint orbits of `U(n)`.** The Hessian of
the height of `X = i diag(x)` at `p = i diag(s)` has kernel exactly the centralizer of `p`, so that
it descends to a nondegenerate form on the tangent model of the orbit, exactly when `x_j ≠ x_k`
for every pair with `s_j ≠ s_k`. -/
theorem ker_heightHessian_unitaryTorusLieMap_eq_ker_ad_iff (s x : ι → ℝ) :
    LinearMap.ker ((unitaryLieAlgebra ι).reTraceForm.heightHessian (unitaryTorusLieMap ι s)
        (unitaryTorusLieMap ι x)) =
        LinearMap.ker (ad ℝ (unitaryLieAlgebra ι) (unitaryTorusLieMap ι s)) ↔
      ∀ j k, s j ≠ s k → x j ≠ x k := by
  -- Any linear order of the indices gives a root-plane decomposition.
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h := isRootPlaneDecomposition_unitaryLieAlgebra.ker_heightHessian_eq_ker_ad_iff
    (fun p h ↦ by
      have h₂ := finrank_range_unitaryRootVector p.property.ne
      rw [h, finrank_bot] at h₂
      exact two_ne_zero h₂.symm)
    ⟨_, LinearMap.mem_range_self _ s⟩ ⟨_, LinearMap.mem_range_self _ x⟩
  simp only [unitaryRoot_mk, sub_ne_zero] at h
  rw [h]
  refine ⟨fun h j k hs ↦ ?_, fun h p ↦ h p.val.1 p.val.2⟩
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact h ⟨(j, k), hjk⟩ hs
  · exact absurd rfl hs
  · exact (h ⟨(k, j), hjk⟩ hs.symm).symm

/-! ### Examples -/

/-- **The pairs inverted by an indicator.** For `c > 0`, the pairs `a < b` inverted by
`Pi.single l c`, that is, with `Pi.single l c b < Pi.single l c a`, are the pairs `(l, b)` with
`l < b`, so there are `n - 1 - l` of them. -/
theorem card_filter_lt_and_single_lt {n : ℕ} {M : Type*} [Zero M] [LinearOrder M] {c : M}
    (hc : 0 < c) (l : Fin n) :
    #{p : Fin n × Fin n | p.1 < p.2 ∧ (Pi.single l c : Fin n → M) p.2 <
        (Pi.single l c : Fin n → M) p.1} = n - 1 - l := by
  rw [← Fin.card_Ioi]
  -- A pair `a < b` counts exactly when `a = l`, and it is then determined by `b ∈ (l, n)`.
  have hcount (p : Fin n × Fin n) :
      (p.1 < p.2 ∧ (Pi.single l c : Fin n → M) p.2 < (Pi.single l c : Fin n → M) p.1) ↔
        p.1 = l ∧ l < p.2 := by
    by_cases h₁ : p.1 = l
    · subst h₁
      by_cases h₂ : p.2 = p.1 <;> simp [h₂, hc, lt_iff_le_and_ne]
    · by_cases h₂ : p.2 = l <;> simp [h₁, h₂, hc.not_gt]
  rw [Finset.filter_congr fun p _ ↦ hcount p]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) fun b hb ↦ ?_
  · rw [Finset.mem_filter] at hp
    exact Finset.mem_Ioi.mpr hp.2.2
  · rw [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.1.trans hq.2.1.symm) hpq
  · exact ⟨(l, b), by simpa using Finset.mem_Ioi.mp hb, rfl⟩

/-- **The heights on `ℂP^(n-1)`.** The coadjoint orbit of `U(n)` through `i E_(j j)`, the
projective space `ℂP^(n-1)`, lies on a wall of the Weyl chamber. At its torus point `i E_(j j)` the
height of a regular `X = i diag(x)`, with `x` strictly antitone, has Morse index `2 (n - 1 - j)`.
So the indices over the `n` torus points are `0, 2, …, 2 n - 2`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_single {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictAnti x) (j : Fin n) :
    sigNeg ((unitaryLieAlgebra (Fin n)).reTraceForm.heightHessian
        (unitaryTorusLieMap (Fin n) (Pi.single j 1))
        (unitaryTorusLieMap (Fin n) x)).toQuadraticMap =
      2 * (n - 1 - j) := by
  rw [sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap,
    ← card_filter_lt_and_single_lt (zero_lt_one' ℝ) j, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  -- Since `x` is strictly antitone, a pair `a < b` counts when `E_j` inverts it.
  refine congrArg (2 * ·) (Fintype.card_congr ((Equiv.subtypeEquivRight fun q ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : Fin n × Fin n ↦
      (Pi.single j 1 : Fin n → ℝ) p.2 < (Pi.single j 1 : Fin n → ℝ) p.1)))
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr (hx q.property)), sub_pos]

/-- **The Poincaré polynomial check for `U(3)`.** For strictly antitone `μ` and `x` in `ℝ³`, the
Morse indices of the height of `i diag(x)` at the six torus points `i diag(μ ∘ σ)` of the full flag
manifold `U(3) / T` are `6, 4, 4, 2, 2, 0`, matching the Poincaré polynomial
`1 + 2 t² + 2 t⁴ + t⁶` of `U(3) / T`. -/
theorem map_sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_fin_three {μ x : Fin 3 → ℝ}
    (hμ : StrictAnti μ) (hx : StrictAnti x) :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map (fun σ : Equiv.Perm (Fin 3) ↦
        sigNeg ((unitaryLieAlgebra (Fin 3)).reTraceForm.heightHessian
          (unitaryTorusLieMap (Fin 3) (μ ∘ ⇑σ)) (unitaryTorusLieMap (Fin 3) x)).toQuadraticMap) =
      {0, 2, 2, 4, 4, 6} := by
  rw [Multiset.map_congr rfl fun σ _ ↦
    sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm hμ hx σ]
  decide

end TauCeti
