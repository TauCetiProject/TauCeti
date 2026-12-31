/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.NormalFan.Divisor
import TauCeti.Geometry.Convex.Cone.Saturation
import TauCeti.Geometry.Toric.Algebraic.Lattice.Dual
import TauCeti.Geometry.Toric.Delzant.Edge

/-!
# Lattice points of a smooth polytope generate the dual semigroups of its normal cones

Let `P = {x ∈ V* | k j ≤ ⟨x, u j⟩ for every j}` be a lattice Delzant polytope, and let `m` be a
lattice point of `P`, not necessarily a vertex. This file proves that the differences `m' - m`, for
the lattice points `m'` of `P`, generate the dual semigroup `σ_m^∨ ∩ M` of the normal cone `σ_m` of
`P` at `m` (`TauCeti.Toric.IsDelzant.closure_image_sub_eq_dualSemigroup`). In the terminology of
Cox, Little and Schenck, a smooth polytope is very ample. This is what makes the morphism to
projective space given by the lattice points of `P` a closed immersion on the chart of `σ_m`: the
functions `χ^{m' - m}` generate the coordinate ring `R[σ_m^∨ ∩ M]`.

At a vertex `w` the edge characters `ε_j`, dual to the normals of the facets through `w`, generate
`σ_w^∨ ∩ M`, and `w + ε_j` is a lattice point of `P`, since the edge leaving `w` along `ε_j` ends
at a vertex `w + ℓ ε_j` with `ℓ` a positive integer. For a general lattice point `m` the dual
semigroup also contains the opposites of the edge characters along the face of `m`, and these are
reached because a positive multiple of every element of `σ_m^∨ ∩ M` is a sum of differences `w - m`
with `w` a vertex.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, §3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §2.2 (very ample polytopes) and Theorem 6.1.7.
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {k : ι → ℤ} {m : N →+ ℤ} {x : StrongDual ℝ V}

namespace IsDelzant

variable (hi : IsIntegralLattice i)

/-- The real extension of an integral character, as a covector, on a lattice vector. -/
private theorem apply_eq_intCast {y : StrongDual ℝ V} (hy : hi.realCharacter m = y) (n : N) :
    y (i n) = m n := by
  rw [← ContinuousLinearMap.coe_coe y, ← hy, IsIntegralLattice.realCharacter_apply]

/-- The edge character `ε_j` at a vertex, dual to the normals of the facets through the vertex. -/
private def edgeCharacter {w : StrongDual ℝ V} (hw : IsSmoothVertex i u (fun j ↦ (k j : ℝ)) w)
    (j : activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) w) : N →+ ℤ :=
  (hw.basis.coord j).toAddMonoidHom

private theorem edgeCharacter_apply {w : StrongDual ℝ V}
    (hw : IsSmoothVertex i u (fun j ↦ (k j : ℝ)) w)
    (j : activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) w) (n : N) :
    edgeCharacter hw j n = hw.basis.repr n j :=
  rfl

private theorem sum_apply_zsmul_edgeCharacter {w : StrongDual ℝ V}
    (hw : IsSmoothVertex i u (fun j ↦ (k j : ℝ)) w)
    [Fintype (activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) w)] (s : N →+ ℤ) :
    ∑ j : activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) w, s (u j) • edgeCharacter hw j = s := by
  refine AddMonoidHom.ext fun n ↦ ?_
  simpa [edgeCharacter] using
    DFunLike.congr_fun (hw.basis.sum_dual_apply_smul_coord s.toIntLinearMap) n

variable [Finite ι] (hΔ : IsDelzant i u fun j ↦ (k j : ℝ))

include hΔ in
/-- The first lattice point on the edge leaving a vertex `w` along `ε_j` lies in the polytope. -/
private theorem le_add_edgeCharacter_apply {w : StrongDual ℝ V} {n : N →+ ℤ}
    (hwP : w ∈ (facetPolyhedron i u fun j ↦ (k j : ℝ)).extremePoints ℝ)
    (hn : hi.realCharacter n = w)
    (j : activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) w) (l : ι) :
    k l ≤ (n + edgeCharacter (hΔ.isSmoothVertex w hwP) j) (u l) := by
  set hw := hΔ.isSmoothVertex w hwP
  -- The edge ends at the lattice point `n' = n + t ε_j` with `t` a positive integer.
  set w' := hΔ.edgeEnd hi ⟨w, hwP⟩ j
  obtain ⟨n', hn'⟩ := (hΔ.isSmoothVertex _ w'.property).exists_realCharacter_eq hi
  have ht : 0 < n' (u j) - k j := by
    have := hΔ.lt_apply_edgeEnd hi (v := ⟨w, hwP⟩) (j := j)
    rw [apply_eq_intCast hi hn'] at this
    exact sub_pos.2 (by exact_mod_cast this)
  have hl : n' (u l) = n (u l) + (n' (u j) - k j) * edgeCharacter hw j (u l) := by
    have h := DFunLike.congr_fun
      (hΔ.coe_edgeEnd_eq_add_smul hi (v := ⟨w, hwP⟩) (j := j)) (i (u l))
    rw [add_apply, smul_apply, smul_eq_mul, IsSmoothVertex.edgeBasis_eq_dualBasis,
      hi.dualBasis_apply_apply_eq_repr, apply_eq_intCast hi hn', apply_eq_intCast hi hn',
      apply_eq_intCast hi hn] at h
    rw [edgeCharacter_apply]
    exact_mod_cast h
  have hP {n₀ : N →+ ℤ} {y : StrongDual ℝ V} (hy : hi.realCharacter n₀ = y)
      (hyP : y ∈ (facetPolyhedron i u fun j ↦ (k j : ℝ)).extremePoints ℝ) : k l ≤ n₀ (u l) :=
    (hΔ.mem_divisorWeights_polytopeDivisor_iff hi).1
      ((hΔ.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron hi hy).2
        (extremePoints_subset hyP)) l
  have h₁ := hP hn hwP
  have h₂ := hP hn' w'.property
  rw [add_apply]
  rcases le_or_gt 0 (edgeCharacter hw j (u l)) with h | h <;> nlinarith

include hΔ in
/-- A positive multiple of every element of the dual semigroup of the normal cone at a lattice point
`m` is a sum of differences `n - m`, for `n` a vertex. -/
private theorem dualSemigroup_le_nsmulSaturation (hm : hi.realCharacter m = x)
    (hx : x ∈ facetPolyhedron i u fun j ↦ (k j : ℝ)) :
    dualSemigroup hi (normalCone i u (fun j ↦ (k j : ℝ)) x) ≤
      (AddSubmonoid.closure ((· - m) '' {n | ∃ w ∈ (facetPolyhedron i u fun j ↦
        (k j : ℝ)).extremePoints ℝ, hi.realCharacter n = w})).nsmulSaturation := by
  have := hi.finiteDimensional
  have := hi.dual.free
  have hfin : {n | ∃ w ∈ (facetPolyhedron i u fun j ↦ (k j : ℝ)).extremePoints ℝ,
      hi.realCharacter n = w}.Finite := by
    refine ((finite_extremePoints_facetPolyhedron (i := i) (u := u)
      (c := fun j ↦ (k j : ℝ))).image ((↑) : StrongDual ℝ V → V →ₗ[ℝ] ℝ)).preimage
      hi.realCharacter_injective.injOn |>.subset ?_
    rintro n ⟨w, hw, hn⟩
    exact ⟨w, hw, hn.symm⟩
  intro s hs
  rw [((AddSubmonoid.fg_iff _).2 ⟨_, rfl, hfin.image _⟩).mem_nsmulSaturation_iff_forall_nonneg]
  intro φ hφ
  -- A functional on the characters is evaluation at a lattice vector `n`; nonnegativity on the
  -- differences says that the pairing with `n` is minimized over the polytope at `m`.
  obtain ⟨n, rfl⟩ := hi.exists_eval_eq φ
  have hmem : i n ∈ normalCone i u (fun j ↦ (k j : ℝ)) x := by
    refine (hΔ.mem_normalCone_iff hi hx).2 fun z hz ↦ ?_
    obtain ⟨v, hv, hmin⟩ := hΔ.isCompact.exists_mem_extremePoints_isMinOn hΔ.nonempty
      (ContinuousLinearMap.apply ℝ ℝ (i n))
    refine le_trans ?_ (by simpa using hmin hz)
    obtain ⟨m', hm'⟩ := (hΔ.isSmoothVertex v hv).exists_realCharacter_eq hi
    have h := hφ _ (AddSubmonoid.subset_closure ⟨m', ⟨v, hv, hm'⟩, rfl⟩)
    rw [apply_eq_intCast hi hm, apply_eq_intCast hi hm']
    exact_mod_cast sub_nonneg.1 (by simpa using h)
  simpa using (mem_dualSemigroup hi s).1 hs hmem

/-- An element of the dual semigroup of the normal cone at a lattice point `m` is generated by the
differences `m' - m` as soon as its opposite is. -/
private theorem mem_closure_of_neg_mem (hm : hi.realCharacter m = x)
    (hx : x ∈ facetPolyhedron i u fun j ↦ (k j : ℝ)) {t : N →+ ℤ}
    (ht : t ∈ dualSemigroup hi (normalCone i u (fun j ↦ (k j : ℝ)) x))
    (ht' : -t ∈ AddSubmonoid.closure
      ((· - m) '' (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi))) :
    t ∈ AddSubmonoid.closure
      ((· - m) '' (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi)) := by
  obtain ⟨n, hn, hnt⟩ := AddSubmonoid.mem_nsmulSaturation.1
    (hΔ.dualSemigroup_le_nsmulSaturation hi hm hx ht)
  have hnt' : n • t ∈ AddSubmonoid.closure
      ((· - m) '' (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi)) := by
    refine AddSubmonoid.closure_mono (image_mono ?_) hnt
    rintro m' ⟨w, hw, hm'⟩
    exact (hΔ.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron hi hm').2
      (extremePoints_subset hw)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show t = (0 + l + 1) • t + l • -t by module]
  exact add_mem hnt' (nsmul_mem ht' l)

/-- **A smooth polytope is very ample.** For a lattice point `m` of a lattice Delzant polytope `P`,
the differences `m' - m`, for the lattice points `m'` of `P`, generate the dual semigroup of the
normal cone of `P` at `m`. The lattice points of `P` are the character weights of its divisor
(`TauCeti.Toric.IsDelzant.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron`). -/
theorem closure_image_sub_eq_dualSemigroup (hm : hi.realCharacter m = x)
    (hx : x ∈ facetPolyhedron i u fun j ↦ (k j : ℝ)) :
    AddSubmonoid.closure
        ((· - m) '' (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi)) =
      dualSemigroup hi (normalCone i u (fun j ↦ (k j : ℝ)) x) := by
  classical
  have := hi.finiteDimensional
  set S := AddSubmonoid.closure
    ((· - m) '' (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi))
  have hmem {n : N →+ ℤ} (hn : ∀ j, k j ≤ n (u j)) : n - m ∈ S :=
    AddSubmonoid.subset_closure ⟨n, (hΔ.mem_divisorWeights_polytopeDivisor_iff hi).2 hn, rfl⟩
  have hact {n : N →+ ℤ} {y : StrongDual ℝ V} (hn : hi.realCharacter n = y) {j : ι}
      (hj : j ∈ activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) y) : n (u j) = k j := by
    have := mem_activeSet_facetPairing.1 hj
    rwa [apply_eq_intCast hi hn, Int.cast_inj] at this
  refine le_antisymm (AddSubmonoid.closure_le.2 ?_) fun s hs ↦ ?_
  · rintro _ ⟨n, hn, rfl⟩
    refine (mem_dualSemigroup_normalCone_iff hi).2 fun j hj ↦ ?_
    rw [sub_apply, hact hm hj, sub_nonneg]
    exact (hΔ.mem_divisorWeights_polytopeDivisor_iff hi).1 hn j
  -- Choose a vertex `w` on every facet through `m`, with character `n`.
  obtain ⟨w, hwP, hsub⟩ := exists_mem_extremePoints_activeSet_subset hΔ.isCompact hx
  have hw := hΔ.isSmoothVertex w hwP
  obtain ⟨n, hn⟩ := hw.exists_realCharacter_eq hi
  have hmn : m - n ∈ S := by
    refine hΔ.mem_closure_of_neg_mem hi hm hx
      ((mem_dualSemigroup_normalCone_iff hi).2 fun j hj ↦ ?_) ?_
    · rw [sub_apply, hact hm hj, hact hn (hsub hj), sub_self]
    · rw [neg_sub]
      exact AddSubmonoid.subset_closure ⟨n,
        (hΔ.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron hi hn).2
          (extremePoints_subset hwP), rfl⟩
  -- The edge characters at `w` lie in `S`, and so do the opposites of those along the face of `m`.
  have hedge (j) : edgeCharacter hw j ∈ S := by
    have := add_mem (hmem (hΔ.le_add_edgeCharacter_apply hi hwP hn j)) hmn
    rwa [show n + edgeCharacter hw j - m + (m - n) = edgeCharacter hw j by abel] at this
  have := Fintype.ofFinite (activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) w)
  rw [← sum_apply_zsmul_edgeCharacter hw s]
  refine sum_mem fun j _ ↦ ?_
  rcases le_or_gt 0 (s (u j)) with h | h
  · rw [← Int.toNat_of_nonneg h, natCast_zsmul]
    exact nsmul_mem (hedge j) _
  · have he : -edgeCharacter hw j ∈ S := by
      refine hΔ.mem_closure_of_neg_mem hi hm hx
        ((mem_dualSemigroup_normalCone_iff hi).2 fun l hl ↦ ?_) (by rw [neg_neg]; exact hedge j)
      have hlj : j ≠ ⟨l, hsub hl⟩ := fun hj ↦
        h.not_ge ((mem_dualSemigroup_normalCone_iff hi).1 hs j (hj ▸ hl))
      rw [neg_apply, edgeCharacter_apply, hw.basis_repr_self ⟨l, hsub hl⟩,
        Finsupp.single_eq_of_ne hlj, neg_zero]
    rw [← neg_neg (s (u j)), neg_smul, ← smul_neg, ← Int.toNat_of_nonneg (neg_nonneg.2 h.le),
      natCast_zsmul]
    exact nsmul_mem he _

end IsDelzant

end TauCeti.Toric
