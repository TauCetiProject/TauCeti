/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Multiplicity
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Spectrum
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Invariant forms on a module restricted along a triple

Let `(h, e, f)` be a zero-inclusive `sl₂` triple in a Lie algebra `L`
(`TauCeti.IsSl2TripleOrZero`), and let `M` be a finite-dimensional `L`-module over a field `K` of
characteristic zero carrying a nondegenerate invariant bilinear form `B`, for instance the
standard module of an orthogonal or symplectic Lie algebra. Write `M_j` for the eigenspace of `h`
at `j`, and `U_n = ker e ∩ M_n` for the space of primitive vectors of weight `n`: in a
decomposition of `M` into standard modules `V(k)`, these are the highest weight vectors of the
summands `V(n)`. When `K` is algebraically closed, `dim U_n` is the multiplicity `m_n` of
`V(n)` in `M` restricted to `sl₂`
(`TauCeti.IsSl2TripleOrZero.isotypicMultiplicity_eq_finrank_ker_toEnd_e_inf_eigenspace`).

This file equips `U_n` with the form `γ_n(u, v) = B(u, fⁿ v)`
(`LinearMap.BilinForm.primitiveForm`) and proves:

* `γ_n` is nondegenerate whenever `B` is
  (`TauCeti.IsSl2TripleOrZero.nondegenerate_primitiveForm`);
* `γ_n(v, u) = ±(-1)ⁿ γ_n(u, v)`, the sign `+` for symmetric `B` and `-` for alternating `B`.
  So for symmetric `B` the form `γ_n` is symmetric when `n` is even and alternating when `n` is
  odd, and for alternating `B` it is alternating when `n` is even and symmetric when `n` is odd.

Since a nondegenerate alternating form lives only in even dimension, this gives parity
conditions on `dim U_n` over any field of characteristic zero
(`TauCeti.IsSl2TripleOrZero.even_finrank_ker_toEnd_e_inf_eigenspace_of_isSymm`,
`TauCeti.IsSl2TripleOrZero.even_finrank_ker_toEnd_e_inf_eigenspace_of_isAlt`).
Over an algebraically closed field of characteristic zero these become parity conditions on the
multiplicities: **if `B` is symmetric, every `V(n)` with `n` odd occurs with
even multiplicity; if `B` is alternating, every `V(n)` with `n` even does**
(`TauCeti.IsSl2TripleOrZero.even_isotypicMultiplicity_of_isSymm`,
`TauCeti.IsSl2TripleOrZero.even_isotypicMultiplicity_of_isAlt`). As `e` acts on `V(n)` by a
single Jordan block of size `n + 1`, over such an algebraically closed field the nilpotent element
`e` of a triple in `so(V)` has every even Jordan block size occurring an even number of times,
and in `sp(V)` every odd one does.

The nondegeneracy of `γ_n` needs no decomposition of `M` into irreducible modules. The form `B`
pairs `M_n` only with `M_(-n)` (`LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_genEigenspace`),
`fⁿ` maps `M_n` onto `M_(-n)`
(`TauCeti.IsSl2TripleOrZero.bijOn_toEnd_f_pow_eigenspace`), and `M_n = U_n + f M_(n+2)`
(`TauCeti.IsSl2TripleOrZero.eigenspace_eq_ker_toEnd_e_inf_eigenspace_sup_map_toEnd_f`). A vector
`u ∈ U_n` has `f^(n+1) u = 0`, so `B(u, fⁿ (f y)) = ±B(f^(n+1) u, y) = 0`; if moreover
`γ_n(u, U_n) = 0`, then `u` is orthogonal to all of `M_(-n)`, hence to all of `M`, and `u = 0`.
By the same two orthogonality relations, `B` pairs a primitive vector of weight `m` with `fʲ v`, for
`v` of weight `n` and `j ≤ n`, trivially unless `m = n = j`.

## Main definitions

* `LinearMap.BilinForm.primitiveForm`: the form `γ_n(u, v) = B(u, fⁿ v)` on `ker e ∩ M_n`.

## Main results

* `TauCeti.IsSl2TripleOrZero.apply_toEnd_f_pow_apply_eq_zero`: for `u` primitive of weight `m`, `v`
  of weight `n` and `j ≤ n`, `B(u, fʲ v) = 0` unless `m = n = j`.
* `LinearMap.BilinForm.apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul`: eigenvectors `u` and `v` of
  an element commuting with `f` satisfy `B(u, fⁿ v) = 0` unless their eigenvalues add up to zero,
  over a field.
* `TauCeti.IsSl2TripleOrZero.nondegenerate_primitiveForm`: `γ_n` is nondegenerate.
* `LinearMap.BilinForm.isAlt_primitiveForm_of_isSymm` and
  `LinearMap.BilinForm.isAlt_primitiveForm_of_isAlt`, with their symmetric counterparts: the
  symmetry type of `γ_n`; `LinearMap.BilinForm.isSymm_primitiveForm_iff_even` and
  `LinearMap.BilinForm.isSymm_primitiveForm_iff_odd` are the converses for nonzero `γ_n`.
* `TauCeti.IsSl2TripleOrZero.even_isotypicMultiplicity_of_isSymm` and
  `TauCeti.IsSl2TripleOrZero.even_isotypicMultiplicity_of_isAlt`: the parity conditions.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Chapter VIII, §1, for primitive
  vectors.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, Chapter 5, §5.1.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Appendix, proof of Lemma 10.9.
-/

public section

open LieModule LieAlgebra Module

namespace LinearMap.BilinForm

section CommRing

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] {B : LinearMap.BilinForm R M}

/-! ### The form on the primitive vectors of weight `n` -/

variable (B) in
/-- The **form on the primitive vectors of weight `n`**: for elements `h`, `e`, `f` of `L`, the
bilinear form `γ_n(u, v) = B(u, fⁿ v)` on the vectors of `M` killed by `e` lying in the eigenspace
of `h` at `n`. For a zero-inclusive triple `(h, e, f)` and a nondegenerate invariant `B` it is
nondegenerate (`TauCeti.IsSl2TripleOrZero.nondegenerate_primitiveForm`). -/
def primitiveForm (h e f : L) (n : ℕ) :
    LinearMap.BilinForm R ↥(LinearMap.ker (toEnd R L M e) ⊓ (toEnd R L M h).eigenspace (n : R)) :=
  LinearMap.BilinForm.restrict (B.compl₂ (toEnd R L M f ^ n)) _

@[simp]
theorem primitiveForm_apply (h e f : L) (n : ℕ)
    (u v : ↥(LinearMap.ker (toEnd R L M e) ⊓ (toEnd R L M h).eigenspace (n : R))) :
    B.primitiveForm h e f n u v = B u ((toEnd R L M f ^ n) v) :=
  (rfl)

variable {h e f : L} {n : ℕ}

/-- **Elements commuting with `f` are skew-adjoint for the pairing `B(u, fⁿ v)`.** For an invariant
form `B` and `x` commuting with `f`, `B(x u, fⁿ v) = -B(u, fⁿ (x v))`. -/
theorem apply_lie_toEnd_pow_apply_of_lie_eq_zero (hB : B.lieInvariant L) {x : L} (hfx : ⁅f, x⁆ = 0)
    (n : ℕ) (u v : M) :
    B ⁅x, u⁆ ((toEnd R L M f ^ n) v) = -B u ((toEnd R L M f ^ n) ⁅x, v⁆) := by
  rw [hB, TauCeti.lie_pow_toEnd_of_lie_eq_zero (by rw [← lie_skew, hfx, neg_zero])]

/-- **Orthogonality of eigenvectors for the pairing `B(u, fⁿ v)`.** For an invariant form `B` and
`x` commuting with `f`, eigenvectors `u` and `v` of `x` satisfy `B(u, fⁿ v) = 0` if the sum of their
eigenvalues is regular, for instance if it is a nonzero element of a field. -/
theorem apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul (hB : B.lieInvariant L) {x : L}
    (hfx : ⁅f, x⁆ = 0) {a b : R} (hab : IsSMulRegular R (a + b)) {u v : M} (hu : ⁅x, u⁆ = a • u)
    (hv : ⁅x, v⁆ = b • v) (n : ℕ) : B u ((toEnd R L M f ^ n) v) = 0 := by
  refine (hB.isSkewAdjoint_toEnd x).apply_eq_zero_of_mem_genEigenspace hab
    (End.mem_eigenspace_iff.mpr hu) (End.mem_eigenspace_iff.mpr ?_)
  rw [toEnd_apply_apply, TauCeti.lie_pow_toEnd_of_lie_eq_zero (by rw [← lie_skew, hfx, neg_zero]),
    hv, map_smul]

/-- For a symmetric invariant form `B`, the form `γ_n` is `(-1)ⁿ`-symmetric. -/
theorem primitiveForm_swap_of_isSymm (hB : B.lieInvariant L) (hs : B.IsSymm)
    (u v : ↥(LinearMap.ker (toEnd R L M e) ⊓ (toEnd R L M h).eigenspace (n : R))) :
    B.primitiveForm h e f n v u = (-1) ^ n * B.primitiveForm h e f n u v := by
  rw [primitiveForm_apply, primitiveForm_apply, hs.eq, apply_toEnd_pow_apply_of_lieInvariant hB]

/-- For an alternating invariant form `B`, the form `γ_n` is `-(-1)ⁿ`-symmetric. -/
theorem primitiveForm_swap_of_isAlt (hB : B.lieInvariant L) (ha : B.IsAlt)
    (u v : ↥(LinearMap.ker (toEnd R L M e) ⊓ (toEnd R L M h).eigenspace (n : R))) :
    B.primitiveForm h e f n v u = -((-1) ^ n * B.primitiveForm h e f n u v) := by
  rw [primitiveForm_apply, primitiveForm_apply, ← ha.neg_eq,
    apply_toEnd_pow_apply_of_lieInvariant hB]

/-- For a symmetric invariant form `B` and even `n`, the form `γ_n` is symmetric. -/
theorem isSymm_primitiveForm_of_isSymm (hB : B.lieInvariant L) (hs : B.IsSymm) (hn : Even n) :
    (B.primitiveForm h e f n).IsSymm :=
  ⟨fun u v ↦ by rw [primitiveForm_swap_of_isSymm hB hs, hn.neg_one_pow, one_mul]⟩

/-- For an alternating invariant form `B` and odd `n`, the form `γ_n` is symmetric. -/
theorem isSymm_primitiveForm_of_isAlt (hB : B.lieInvariant L) (ha : B.IsAlt) (hn : Odd n) :
    (B.primitiveForm h e f n).IsSymm :=
  ⟨fun u v ↦ by rw [primitiveForm_swap_of_isAlt hB ha, hn.neg_one_pow, neg_one_mul, neg_neg]⟩

variable [NoZeroDivisors R] [NeZero (2 : R)] in
/-- For a symmetric invariant form `B` and odd `n`, the form `γ_n` is alternating. -/
theorem isAlt_primitiveForm_of_isSymm (hB : B.lieInvariant L) (hs : B.IsSymm) (hn : Odd n) :
    (B.primitiveForm h e f n).IsAlt := fun u ↦ by
  have hu := primitiveForm_swap_of_isSymm (f := f) hB hs u u
  rw [hn.neg_one_pow, neg_one_mul, eq_neg_iff_add_eq_zero, ← two_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left two_ne_zero

/-- For an alternating invariant form `B` and even `n`, the form `γ_n` is alternating. -/
theorem isAlt_primitiveForm_of_isAlt (hB : B.lieInvariant L) (ha : B.IsAlt) (hn : Even n) :
    (B.primitiveForm h e f n).IsAlt := fun u ↦ by
  obtain ⟨k, rfl⟩ := hn
  rw [primitiveForm_apply]
  -- Since `B` is alternating,
  -- `γ(u, u) = B(u, fᵏ fᵏ u) = -B(fᵏ fᵏ u, u) = -(-1)ᵏ B(fᵏ u, fᵏ u) = 0`.
  have hk := apply_toEnd_pow_apply_of_lieInvariant hB f k ((toEnd R L M f ^ k) u) u
  rw [ha.self_eq_zero, mul_zero] at hk
  rw [pow_add, mul_apply_eq_comp, ← ha.neg_eq, hk, neg_zero]

variable [NoZeroDivisors R] [NeZero (2 : R)]

/-- For a symmetric or alternating invariant form `B`, each form `γ_n` is symmetric or
alternating. -/
theorem isSymm_or_isAlt_primitiveForm (hB : B.lieInvariant L) (hsa : B.IsSymm ∨ B.IsAlt) (n : ℕ) :
    (B.primitiveForm h e f n).IsSymm ∨ (B.primitiveForm h e f n).IsAlt := by
  rcases hsa with hs | ha <;> rcases n.even_or_odd with hn | hn
  · exact .inl (isSymm_primitiveForm_of_isSymm hB hs hn)
  · exact .inr (isAlt_primitiveForm_of_isSymm hB hs hn)
  · exact .inr (isAlt_primitiveForm_of_isAlt hB ha hn)
  · exact .inl (isSymm_primitiveForm_of_isAlt hB ha hn)

/-- For a symmetric invariant form `B`, a nonzero form `γ_n` is symmetric exactly when `n` is
even. -/
theorem isSymm_primitiveForm_iff_even (hB : B.lieInvariant L) (hs : B.IsSymm)
    (h0 : B.primitiveForm h e f n ≠ 0) : (B.primitiveForm h e f n).IsSymm ↔ Even n :=
  ⟨fun h' ↦ by_contra fun hn ↦ h0 (TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt
    (IsRegular.of_ne_zero' two_ne_zero).left h'
    (isAlt_primitiveForm_of_isSymm hB hs (Nat.not_even_iff_odd.mp hn))),
    isSymm_primitiveForm_of_isSymm hB hs⟩

/-- For an alternating invariant form `B`, a nonzero form `γ_n` is symmetric exactly when `n` is
odd. -/
theorem isSymm_primitiveForm_iff_odd (hB : B.lieInvariant L) (ha : B.IsAlt)
    (h0 : B.primitiveForm h e f n ≠ 0) : (B.primitiveForm h e f n).IsSymm ↔ Odd n :=
  ⟨fun h' ↦ by_contra fun hn ↦ h0 (TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt
    (IsRegular.of_ne_zero' two_ne_zero).left h'
    (isAlt_primitiveForm_of_isAlt hB ha (Nat.not_odd_iff_even.mp hn))),
    isSymm_primitiveForm_of_isAlt hB ha⟩

end CommRing

end LinearMap.BilinForm

namespace TauCeti

namespace IsSl2TripleOrZero

open LinearMap.BilinForm

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-! ### Nondegeneracy -/

variable {B : LinearMap.BilinForm K M}

/-- **Orthogonality of the strings of primitive vectors.** Let `u` be a primitive vector of weight
`m`, let `v` have weight `n`, and let `j ≤ n`. Then `B(u, fʲ v) = 0` unless `m = n = j`: among the
pairings of `u` with `v, f v, …, fⁿ v`, only `B(u, fⁿ v)` can be nonzero, and only if `m = n`. -/
theorem apply_toEnd_f_pow_apply_eq_zero (t : IsSl2TripleOrZero h e f) (hB : B.lieInvariant L)
    {m n j : ℕ} {u v : M}
    (hu : u ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (m : K))
    (hv : v ∈ (toEnd K L M h).eigenspace (n : K)) (hj : j ≤ n) (hne : ¬(m = n ∧ j = n)) :
    B u ((toEnd K L M f ^ j) v) = 0 := by
  rcases lt_or_ge m j with hmj | hmj
  · -- `B(u, fʲ v) = ±B(fʲ u, v)`, and `fʲ u = 0` for `j > m`.
    have hfu : (toEnd K L M f ^ j) u = 0 :=
      Module.End.pow_map_zero_of_le hmj (t.toEnd_f_pow_succ_apply_eq_zero hu)
    rw [← LinearMap.flip_apply B, apply_toEnd_pow_apply_of_lieInvariant (lieInvariant_flip hB),
      LinearMap.flip_apply, hfu, map_zero, LinearMap.zero_apply, mul_zero]
  · -- Otherwise the weights `m` and `n - 2j` do not add up to zero.
    refine (hB.isSkewAdjoint_toEnd h).apply_eq_zero_of_mem_genEigenspace (.of_ne_zero ?_)
      (Submodule.mem_inf.mp hu).2 (t.toEnd_f_pow_apply_mem_eigenspace hv j)
    rw [← add_sub_assoc, sub_ne_zero]
    exact_mod_cast (by omega : m + n ≠ 2 * j)

/-- **The form on the primitive vectors of weight `n` is left-separating** when the invariant
form `B` is: no nonzero vector `u` of weight `n` killed by `e` has `B(u, fⁿ v) = 0` for all such
`v`. -/
theorem separatingLeft_primitiveForm (t : IsSl2TripleOrZero h e f) (hB : B.lieInvariant L)
    (hsep : LinearMap.SeparatingLeft B) (n : ℕ) :
    LinearMap.SeparatingLeft (B.primitiveForm h e f n) := by
  rintro ⟨u, hu⟩ hγ
  simp only [primitiveForm_apply, Subtype.forall] at hγ
  have hun := (Submodule.mem_inf.mp hu).2
  -- `B u` vanishes on each integral eigenspace `M_j` of `h`.
  have key (j : ℤ) : (toEnd K L M h).eigenspace (j : K) ≤ LinearMap.ker (B u) := by
    intro z hz
    rw [LinearMap.mem_ker]
    by_cases hj : (n : ℤ) + j = 0
    · -- Write `z = fⁿ (p + f y)` with `p` primitive of weight `n` and `y ∈ M_(n+2)`.
      obtain rfl : j = -(n : ℤ) := by omega
      have hz' : z ∈ (toEnd K L M h).eigenspace (-(n : K)) := by simpa using hz
      obtain ⟨x, hx, rfl⟩ := (t.bijOn_toEnd_f_pow_eigenspace n).surjOn hz'
      rw [SetLike.mem_coe, t.eigenspace_eq_ker_toEnd_e_inf_eigenspace_sup_map_toEnd_f n,
        Submodule.mem_sup] at hx
      obtain ⟨p, hp, -, ⟨y, -, rfl⟩, rfl⟩ := hx
      rw [map_add, map_add, hγ p hp, zero_add, ← mul_apply_eq_comp, ← pow_succ]
      -- `B(u, f^(n+1) y) = ±B(f^(n+1) u, y) = 0`.
      have := apply_toEnd_pow_apply_of_lieInvariant hB f (n + 1) u y
      rw [t.toEnd_f_pow_succ_apply_eq_zero hu, map_zero, LinearMap.zero_apply, eq_comm] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    · -- `B` pairs `M_n` with `M_j` trivially.
      exact (hB.isSkewAdjoint_toEnd h).apply_eq_zero_of_mem_genEigenspace
        (.of_ne_zero (by exact_mod_cast hj)) hun hz
  -- These eigenspaces span `M`, so `B u = 0` and `u = 0`.
  have htop := iSup_le key
  rw [t.iSup_eigenspace_toEnd_intCast_eq_top] at htop
  ext
  exact hsep u fun z ↦ htop Submodule.mem_top

/-- **The form on the primitive vectors of weight `n` is nondegenerate.** For a zero-inclusive
triple `(h, e, f)` acting on a finite-dimensional module with a nondegenerate invariant bilinear
form `B`, the form `γ_n(u, v) = B(u, fⁿ v)` on the vectors of weight `n` killed by `e` is
nondegenerate. No symmetry of `B` is needed. -/
theorem nondegenerate_primitiveForm (t : IsSl2TripleOrZero h e f) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (n : ℕ) : (B.primitiveForm h e f n).Nondegenerate := by
  refine ⟨t.separatingLeft_primitiveForm hB hnd.1 n, fun v hv ↦ ?_⟩
  -- Right separation of `γ_n` for `B` is left separation of `γ_n` for the flip of `B`.
  refine t.separatingLeft_primitiveForm (lieInvariant_flip hB)
    (LinearMap.flip_separatingLeft.mpr hnd.2) n v fun u ↦ ?_
  rw [primitiveForm_apply, LinearMap.flip_apply, apply_toEnd_pow_apply_of_lieInvariant hB,
    ← primitiveForm_apply, hv u, mul_zero]

/-! ### Parity of the multiplicities -/

/-- **Primitive vectors of odd weight for a symmetric form.** If `M` carries a nondegenerate
symmetric invariant form, then for odd `n` the space of vectors of weight `n` killed by `e` has
even dimension. -/
theorem even_finrank_ker_toEnd_e_inf_eigenspace_of_isSymm (t : IsSl2TripleOrZero h e f)
    (hB : B.lieInvariant L) (hnd : B.Nondegenerate) (hs : B.IsSymm) {n : ℕ} (hn : Odd n) :
    Even (finrank K
      (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M)) :=
  (isAlt_primitiveForm_of_isSymm hB hs hn).even_finrank (t.nondegenerate_primitiveForm hB hnd n)

/-- **Primitive vectors of even weight for an alternating form.** If `M` carries a nondegenerate
alternating invariant form, then for even `n` the space of vectors of weight `n` killed by `e`
has even dimension. -/
theorem even_finrank_ker_toEnd_e_inf_eigenspace_of_isAlt (t : IsSl2TripleOrZero h e f)
    (hB : B.lieInvariant L) (hnd : B.Nondegenerate) (ha : B.IsAlt) {n : ℕ} (hn : Even n) :
    Even (finrank K
      (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M)) :=
  (isAlt_primitiveForm_of_isAlt hB ha hn).even_finrank (t.nondegenerate_primitiveForm hB hnd n)

variable [IsAlgClosed K]

/-- **The orthogonal parity condition.** Over an algebraically closed field of characteristic
zero, if a finite-dimensional `L`-module `M` carries a nondegenerate symmetric invariant bilinear
form, then for a zero-inclusive triple and odd `n`, the
standard module `V(n)` occurs in `M` restricted to `sl₂` along the triple with even multiplicity.
-/
theorem even_isotypicMultiplicity_of_isSymm (t : IsSl2TripleOrZero h e f)
    (hB : B.lieInvariant L) (hnd : B.Nondegenerate) (hs : B.IsSymm) {n : ℕ} (hn : Odd n) :
    letI := LieRingModule.compLieHom M (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) M (t.toLieHom K)
    Even (isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K n)) := by
  rw [t.isotypicMultiplicity_eq_finrank_ker_toEnd_e_inf_eigenspace]
  exact t.even_finrank_ker_toEnd_e_inf_eigenspace_of_isSymm hB hnd hs hn

/-- **The symplectic parity condition.** Over an algebraically closed field of characteristic
zero, if a finite-dimensional `L`-module `M` carries a nondegenerate alternating invariant bilinear
form, then for a zero-inclusive triple and even `n`,
the standard module `V(n)` occurs in `M` restricted to `sl₂` along the triple with even
multiplicity. -/
theorem even_isotypicMultiplicity_of_isAlt (t : IsSl2TripleOrZero h e f)
    (hB : B.lieInvariant L) (hnd : B.Nondegenerate) (ha : B.IsAlt) {n : ℕ} (hn : Even n) :
    letI := LieRingModule.compLieHom M (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) M (t.toLieHom K)
    Even (isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K n)) := by
  rw [t.isotypicMultiplicity_eq_finrank_ker_toEnd_e_inf_eigenspace]
  exact t.even_finrank_ker_toEnd_e_inf_eigenspace_of_isAlt hB hnd ha hn

end IsSl2TripleOrZero

end TauCeti
