/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Vectors orthogonal to a maximal positive-definite subspace, and the light cone

Let `Q` be a quadratic form on a finite-dimensional vector space over a linearly ordered field,
and let `P` be a subspace on which `Q` is positive definite and whose dimension is the positive
index of inertia `sigPos Q`. Then `Q` is negative semidefinite on the polar-orthogonal complement
of `P`: a vector `x` orthogonal to `P` with `Q x > 0` would enlarge `P` to a positive-definite
subspace of larger dimension (`QuadraticForm.apply_nonpos_of_mem_orthogonal`). If moreover `Q` is
nondegenerate, so is its restriction to that complement, and a vector of the complement with
`Q x ≥ 0` vanishes (`QuadraticForm.eq_zero_of_mem_orthogonal_of_nonneg`).

For the intersection form of a closed oriented four-manifold `X` and a metric `g`, `P` is the
space of self-dual harmonic forms, of dimension `b₂⁺(X)`, and the complement is the space of
anti-self-dual harmonic forms. The second statement says that a nonzero class `l` with `l² ≥ 0`
has a nonzero self-dual part `l⁺`, whatever the metric. This is how a Seiberg–Witten label with
`l² ≥ 0` is kept off the wall `l⁺ = 0`.

When `Q` is nondegenerate and `sigPos Q ≤ 1`, every vector `y` with `Q y > 0` spans such a subspace,
so a vector `x` with `Q x ≥ 0` and `polar Q x y = 0` vanishes
(`QuadraticForm.eq_zero_of_polar_eq_zero_of_nonneg`). This is the light-cone lemma of Lorentzian
geometry: a timelike vector is orthogonal to no nonzero causal vector. It implies that the sign of
`polar Q x y`, for a fixed nonzero `x` with `Q x ≥ 0`, is the same for all `y` in one component of
the cone `{y | Q y > 0}`: if `Q y > 0`, `Q z > 0` and `polar Q y z > 0`, then `polar Q x y` and
`polar Q x z` have the same sign (`QuadraticForm.sign_polar_eq_sign_polar`). Conversely, the sign
of `polar Q x y` tells the two components apart: `y` lies on the side of `z` exactly when
`polar Q x y` has the sign of `polar Q x z` (`QuadraticForm.polar_pos_iff_polar_pos`). For a
four-manifold with `b₂⁺ = 1`, the class `[ω_g]` of a self-dual harmonic form lies in the cone of
positive classes.
So for a nonzero class `l` with `l² ≥ 0`, the sign of `l · [ω_g]`, which places `l` in a
Seiberg–Witten chamber, is the same for all metrics whose classes `[ω_g]` are normalized to pair
positively with a fixed positive class, for instance the class of a symplectic form.

For a symmetric integral form `B` on an abelian group `G`, such as the cup pairing on
`H²(X; ℤ)`, these statements apply to its scalar extension `B_K` to `K ⊗[ℤ] G`, which sees `G`
modulo torsion. If `B x x > 0`, or if `B_K` is nondegenerate, `x` has infinite order and
`B x x ≥ 0`, then `1 ⊗ x` pairs nontrivially with every maximal positive-definite subspace of
`B_K` (`LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_pos`,
`LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_nonneg`).

## Main results

* `QuadraticForm.apply_nonpos_of_mem_orthogonal`: `Q ≤ 0` on the orthogonal complement of a
  positive-definite subspace of dimension `sigPos Q`.
* `QuadraticForm.eq_zero_of_mem_orthogonal_of_nonneg`: for nondegenerate `Q`, a vector of that
  complement with `Q x ≥ 0` vanishes.
* `QuadraticForm.eq_zero_of_polar_eq_zero_of_nonneg`: for nondegenerate `Q` with `sigPos Q ≤ 1`, a
  vector with `Q x ≥ 0` orthogonal to a vector `y` with `Q y > 0` vanishes.
* `QuadraticForm.sign_polar_eq_sign_polar`: for nondegenerate `Q` with `sigPos Q ≤ 1` and a
  nonzero `x` with `Q x ≥ 0`, the sign of `polar Q x y` is constant on each component of the
  positive cone.
* `QuadraticForm.polar_pos_iff_polar_pos`: under the same hypotheses, that sign tells the two
  components of the positive cone apart.
* `LinearMap.BilinForm.apply_self_nonpos_of_sigPos_le_one`: a symmetric bilinear form with
  positive index at most one is negative semidefinite on the orthogonal complement of every vector
  of positive square.
* `LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_pos`,
  `LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_nonneg`: for the scalar extension
  `B_K` of a symmetric integral form, a class `x` with `B x x > 0`, or of infinite order with
  `B x x ≥ 0` when `B_K` is nondegenerate, has `B_K (1 ⊗ x) h ≠ 0` for some `h` in every maximal
  positive-definite subspace.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 5, Lemmas 26 and 29.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Section 2.4.
-/

public section

open Module QuadraticMap

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M] {Q : QuadraticForm K M}

/-- **Negativity off a maximal positive-definite subspace.** If `Q` is positive definite on a
subspace `P` of dimension at least the positive index of inertia, then `Q` is negative
semidefinite on the polar-orthogonal complement of `P`. -/
theorem apply_nonpos_of_mem_orthogonal {P : Submodule K M} (hP : (Q.restrict P).PosDef)
    (hsig : sigPos Q ≤ finrank K P) {x : M}
    (hx : x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin P) : Q x ≤ 0 := by
  by_contra! hpos
  have horth (p : M) (hp : p ∈ P) : polar Q p x = 0 := by
    simpa using LinearMap.BilinForm.mem_orthogonal_iff.mp hx p hp
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hpos
  have hxP : x ∉ P := fun h ↦ by
    have h2 := horth x h
    rw [polar_self, two_nsmul] at h2
    linarith
  -- `P ⊔ K ∙ x` is positive definite, of dimension `finrank P + 1`.
  have hW : (Q.restrict (P ⊔ K ∙ x)).PosDef := by
    rintro ⟨w, hw⟩ hw0
    obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [restrict_apply, QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right,
      horth p hp, smul_zero, add_zero, smul_eq_mul]
    by_cases hp0 : p = 0
    · subst hp0
      simpa [QuadraticMap.map_smul] using
        posDef_restrict_span_singleton hpos ⟨c • x, hy⟩ (by simpa using hw0)
    · exact add_pos_of_pos_of_nonneg (hP ⟨p, hp⟩ (by simpa using hp0))
        (mul_nonneg (mul_self_nonneg c) hpos.le)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ x)
  rw [disjoint_iff.mp ((Submodule.disjoint_span_singleton' hx0).mpr hxP), finrank_bot,
    finrank_span_singleton hx0] at hdim
  have := le_sigPos_of_posDef Q hW
  omega

/-- **The orthogonal complement of a maximal positive-definite subspace is negative definite.**
If `Q` is nondegenerate and positive definite on a subspace `P` of dimension at least the
positive index of inertia, then a vector `x` polar-orthogonal to `P` with `Q x ≥ 0` vanishes. -/
theorem eq_zero_of_mem_orthogonal_of_nonneg (hQ : Q.Nondegenerate) {P : Submodule K M}
    (hP : (Q.restrict P).PosDef) (hsig : sigPos Q ≤ finrank K P) {x : M}
    (hx : x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin P) (hx0 : 0 ≤ Q x) : x = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hQx : Q x = 0 := le_antisymm (apply_nonpos_of_mem_orthogonal hP hsig hx) hx0
  have hcompl := Nondegenerate.isCompl_orthogonal hP.anisotropic.nondegenerate
  -- The polar functional of `x` vanishes on `P` by assumption, and on its complement because
  -- `s ↦ Q (x + s • n) = s * polar Q x n + s ^ 2 * Q n` is nowhere positive.
  have hpolar (z : M) : polar Q x z = 0 := by
    obtain ⟨p, hp, n, hn, rfl⟩ :=
      Submodule.mem_sup.mp (show z ∈ P ⊔ _ from hcompl.sup_eq_top ▸ Submodule.mem_top)
    have hpx : polar Q p x = 0 := by
      simpa using LinearMap.BilinForm.mem_orthogonal_iff.mp hx p hp
    rw [polar_add_right, polar_comm, hpx, zero_add]
    have hle (s : K) : Q n * (s * s) + polar Q x n * s + 0 ≤ 0 := by
      have h := apply_nonpos_of_mem_orthogonal hP hsig
        (Submodule.add_mem _ hx (Submodule.smul_mem _ s hn))
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right, hQx, smul_eq_mul,
        smul_eq_mul] at h
      linarith
    have h := discrim_le_zero_of_nonpos hle
    rw [discrim, mul_zero, sub_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))
  by_contra hx0'
  exact hQ.polarBilin_ne_zero hx0' (LinearMap.ext fun z ↦ hpolar z)

omit [IsStrictOrderedRing K] [FiniteDimensional K M] in
/-- When the positive index of inertia is at most one, a vector `y` with `Q y > 0` spans a maximal
positive-definite subspace, and a vector `x` with `polar Q x y = 0` is orthogonal to it. -/
private theorem sigPos_le_finrank_span_singleton_and_mem_orthogonal (hsig : sigPos Q ≤ 1)
    {x y : M} (hy : 0 < Q y) (hxy : polar Q x y = 0) :
    sigPos Q ≤ finrank K (K ∙ y) ∧ x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (K ∙ y) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  refine ⟨by rwa [finrank_span_singleton hy0],
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [polarBilin_apply_apply, polar_smul_left, polar_comm, hxy, smul_zero]

/-- **The light-cone lemma.** If `Q` is nondegenerate with positive index of inertia at most one,
then a vector `x` with `Q x ≥ 0` which is polar-orthogonal to a vector `y` with `Q y > 0`
vanishes. -/
theorem eq_zero_of_polar_eq_zero_of_nonneg (hQ : Q.Nondegenerate) (hsig : sigPos Q ≤ 1)
    {x y : M} (hy : 0 < Q y) (hxy : polar Q x y = 0) (hx : 0 ≤ Q x) : x = 0 := by
  obtain ⟨hdim, horth⟩ := sigPos_le_finrank_span_singleton_and_mem_orthogonal hsig hy hxy
  exact eq_zero_of_mem_orthogonal_of_nonneg hQ (posDef_restrict_span_singleton hy) hdim horth hx

/-- **The sign of a pairing with a causal vector is constant on each half of the positive cone.**
Let `Q` be nondegenerate with positive index of inertia at most one, and let `x ≠ 0` satisfy
`Q x ≥ 0`. If `Q y > 0`, `Q z > 0` and `polar Q y z > 0`, so that `y` and `z` lie in the same
component of the cone `{y | Q y > 0}`, then `polar Q x y` and `polar Q x z` have the same sign. -/
theorem sign_polar_eq_sign_polar (hQ : Q.Nondegenerate) (hsig : sigPos Q ≤ 1) {x y z : M}
    (hx : 0 ≤ Q x) (hx0 : x ≠ 0) (hy : 0 < Q y) (hz : 0 < Q z) (hyz : 0 < polar Q y z) :
    SignType.sign (polar Q x y) = SignType.sign (polar Q x z) := by
  set a := polar Q x y
  set b := polar Q x z
  have ha : a ≠ 0 := fun h ↦ hx0 (eq_zero_of_polar_eq_zero_of_nonneg hQ hsig hy h hx)
  have hb : b ≠ 0 := fun h ↦ hx0 (eq_zero_of_polar_eq_zero_of_nonneg hQ hsig hz h hx)
  -- If the signs differed, `w = -b • y + a • z` would satisfy `Q w > 0` and `polar Q x w = 0`.
  have hab : 0 < a * b := by
    by_contra! hab
    have hab' : a * b < 0 := lt_of_le_of_ne hab (mul_ne_zero ha hb)
    refine hx0 (eq_zero_of_polar_eq_zero_of_nonneg hQ hsig (y := -b • y + a • z) ?_ ?_ hx)
    · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
        polar_smul_right, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have := mul_pos (mul_self_pos.mpr (neg_ne_zero.mpr hb)) hy
      have := mul_pos (mul_self_pos.mpr ha) hz
      nlinarith [hab']
    · rw [polar_add_right, polar_smul_right, polar_smul_right, smul_eq_mul, smul_eq_mul]
      ring
  rcases ha.lt_or_gt with ha' | ha'
  · rw [sign_neg ha', sign_neg (by nlinarith)]
  · rw [sign_pos ha', sign_pos (by nlinarith)]

/-- **A causal vector detects the halves of the positive cone.** Let `Q` be nondegenerate with
positive index of inertia at most one, and let `x ≠ 0` satisfy `Q x ≥ 0`. If `Q y > 0`, `Q z > 0`
and `polar Q x z > 0`, then `y` lies in the component of the cone `{y | Q y > 0}` containing `z`,
`polar Q y z > 0`, exactly when `polar Q x y > 0`. -/
theorem polar_pos_iff_polar_pos (hQ : Q.Nondegenerate) (hsig : sigPos Q ≤ 1) {x y z : M}
    (hx : 0 ≤ Q x) (hx0 : x ≠ 0) (hy : 0 < Q y) (hz : 0 < Q z) (hxz : 0 < polar Q x z) :
    0 < polar Q y z ↔ 0 < polar Q x y := by
  have key {y : M} (hy : 0 < Q y) (hyz : 0 < polar Q y z) : 0 < polar Q x y := by
    have h := sign_polar_eq_sign_polar hQ hsig hx hx0 hy hz hyz
    rw [sign_pos hxz, sign_eq_one_iff] at h
    exact h
  refine ⟨key hy, fun hxy ↦ ?_⟩
  -- `y` is not orthogonal to `z`; if `polar Q y z < 0`, then `-y` lies on the side of `z`.
  have hyz : polar Q y z ≠ 0 := fun h ↦ by
    simp [eq_zero_of_polar_eq_zero_of_nonneg hQ hsig hz h hy.le] at hy
  refine hyz.lt_or_gt.resolve_left fun hyz ↦ ?_
  have := key (y := -y) (by rwa [QuadraticMap.map_neg]) (by rw [polar_neg_left]; linarith)
  rw [polar_neg_right] at this
  linarith

end QuadraticForm

/-- **Negativity off a positive vector when the positive index is one.** Let `B` be a symmetric
bilinear form with positive index of inertia at most one, and let `B h h > 0`. Then `B` is negative
semidefinite on the orthogonal complement of `h`: `B d d ≤ 0` whenever `B d h = 0`. This is the
hypothesis of the lemmas in `TauCeti.LinearAlgebra.BilinearForm.HodgeIndex`. -/
theorem LinearMap.BilinForm.apply_self_nonpos_of_sigPos_le_one {K M : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {B : LinearMap.BilinForm K M} (hB : B.IsSymm) (hsig : sigPos B.toQuadraticMap ≤ 1) {h d : M}
    (hh : 0 < B h h) (hd : B d h = 0) : B d d ≤ 0 := by
  obtain ⟨hdim, horth⟩ := QuadraticForm.sigPos_le_finrank_span_singleton_and_mem_orthogonal
    (Q := B.toQuadraticMap) (x := d) (y := h) hsig hh
    (by rw [LinearMap.BilinMap.polar_toQuadraticMap, hB.eq h d, hd, add_zero])
  exact QuadraticForm.apply_nonpos_of_mem_orthogonal (posDef_restrict_span_singleton hh) hdim horth

/-! ### Scalar extensions of integral forms -/

namespace LinearMap.BilinForm

open scoped TensorProduct

variable {K G : Type*} [Field K] [AddCommGroup G] [Module ℤ G] {B : LinearMap.BilinForm ℤ G}
  {P : Submodule K (K ⊗[ℤ] G)}

/-- For a symmetric integral form `B`, a tensor `1 ⊗ x` on which `B_K` vanishes against a subspace
`P` is polar-orthogonal to `P`. -/
private theorem one_tmul_mem_orthogonal (hB : LinearMap.IsSymm B) {x : G}
    (hx : ∀ h ∈ P, B.baseChange K (1 ⊗ₜ x) h = 0) :
    (1 : K) ⊗ₜ[ℤ] x ∈ orthogonal (B.baseChange K).toQuadraticMap.polarBilin P :=
  mem_orthogonal_iff.mpr fun h hh ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, BilinMap.polar_toQuadraticMap,
      ← (IsSymm.baseChange K hB).eq, RingHom.id_apply, hx h hh, add_zero]

/-- The quadratic form of the scalar extension `B_K` of an integral form takes the value `B x x`
on `1 ⊗ x`. -/
private theorem toQuadraticMap_baseChange_one_tmul (x : G) :
    (B.baseChange K).toQuadraticMap ((1 : K) ⊗ₜ[ℤ] x) = B x x := by
  simp

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K (K ⊗[ℤ] G)]

/-- **A positive vector meets every maximal positive-definite subspace.** Let `B` be a symmetric
integral form on an abelian group `G`, with scalar extension `B_K` to an ordered field `K`, and let
`P` be a subspace of `K ⊗[ℤ] G` on which `B_K` is positive definite, of dimension at least the
positive index of inertia of `B_K`. If `B x x > 0`, then `B_K (1 ⊗ x) h ≠ 0` for some `h ∈ P`. For
the intersection form of a four-manifold, `P` is the space of self-dual harmonic forms of a
metric, and this says that a class of positive square has a nonzero self-dual part. -/
theorem exists_mem_baseChange_one_tmul_ne_zero_of_pos (hB : LinearMap.IsSymm B)
    (hP : ((B.baseChange K).toQuadraticMap.restrict P).PosDef)
    (hsig : sigPos (B.baseChange K).toQuadraticMap ≤ finrank K P) {x : G} (hx : 0 < B x x) :
    ∃ h ∈ P, B.baseChange K (1 ⊗ₜ x) h ≠ 0 := by
  by_contra! h
  have hle := QuadraticForm.apply_nonpos_of_mem_orthogonal hP hsig (one_tmul_mem_orthogonal hB h)
  rw [toQuadraticMap_baseChange_one_tmul] at hle
  exact (show (0 : K) < B x x by exact_mod_cast hx).not_ge hle

/-- **A causal vector of infinite order meets every maximal positive-definite subspace.** Let `B`
be a symmetric integral form on an abelian group `G` whose scalar extension `B_K` to an ordered
field `K` is nondegenerate, and let `P` be a subspace of `K ⊗[ℤ] G` on which `B_K` is positive
definite, of dimension at least the positive index of inertia of `B_K`. If `x` has infinite
additive order and `B x x ≥ 0`, then `B_K (1 ⊗ x) h ≠ 0` for some `h ∈ P`. For the intersection
form of a four-manifold, `P` is the space of self-dual harmonic forms of a metric, and this says
that a non-torsion class `l` with `l² ≥ 0` has a nonzero self-dual part `l⁺`. -/
theorem exists_mem_baseChange_one_tmul_ne_zero_of_nonneg (hB : LinearMap.IsSymm B)
    (hQ : (B.baseChange K).toQuadraticMap.Nondegenerate)
    (hP : ((B.baseChange K).toQuadraticMap.restrict P).PosDef)
    (hsig : sigPos (B.baseChange K).toQuadraticMap ≤ finrank K P) {x : G}
    (hx : ¬IsOfFinAddOrder x) (hxx : 0 ≤ B x x) :
    ∃ h ∈ P, B.baseChange K (1 ⊗ₜ x) h ≠ 0 := by
  by_contra! h
  refine hx (TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder.mp
    (QuadraticForm.eq_zero_of_mem_orthogonal_of_nonneg hQ hP hsig (one_tmul_mem_orthogonal hB h)
      ?_))
  rw [toQuadraticMap_baseChange_one_tmul]
  exact_mod_cast hxx

end LinearMap.BilinForm
