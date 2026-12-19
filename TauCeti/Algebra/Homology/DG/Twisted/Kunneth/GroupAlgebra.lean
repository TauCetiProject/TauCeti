/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.TensorProduct
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.Algebra.Homology.Contraction.Linear.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.Trivial

/-!
# Acyclicity away from the minimum for products of twisted complexes over group algebras

Let `A` be an algebra over a commutative ring `R` with an augmentation `ε : A → R`, let `P` be a
finite set graded by `ind`, and let `a : P → P → A` be a matrix with entries only from a generator
to one of index one less. With coefficients in `A` itself, trivially graded and with zero
differential, the twisted differential of `a` is `(D v) y = Σ_x v x * a x y` on `P → A`. Say that
it is *acyclic away from* a generator `q` of minimal index if every cycle `v` whose coefficient at
`q` has augmentation zero is a boundary. Over the group algebra `R[π₁(Y, y₀)]` of an aspherical
space, this is the hypothesis `hres` to which the fibration theorem of DG Morse homology reduces (in
the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra` and its
variants), and a product of bases leads to the Koszul tensor product of two such complexes.

This file proves that acyclicity away from the minimum passes to that tensor product. For matrices
`a` over `R[G]` on `P` and `b` over `R[H]` on `Q`, the **tensor matrix**
(`TauCeti.monoidAlgebraTensorMatrix`) over `R[G × H]` on `P × Q` has the entry `a x x'` from
`(x, y)` to `(x', y)`, read through `G → G × H`, the entry `(-1) ^ ind x • b y y'` from `(x, y)`
to `(x, y')`, read through `H → G × H`, and no other entries. If `a` is acyclic away from `q`, and
`b` squares to zero, has entries of augmentation zero into a generator `q'` of minimal index and is
acyclic away from `q'`, then the tensor matrix is acyclic away from `(q, q')`
(`TauCeti.exists_twistedDifferential_monoidAlgebraTensorMatrix_eq`).

The proof has two steps.

* **A contracting homotopy.** When `A` is projective as an `R`-module, as a group algebra is, the
  complex `P → A` of a matrix that squares to zero and is acyclic away from `q` contracts onto the
  generator `q` through an `R`-linear map `h` raising the index by one:
  `D h + h D = id - ε(· q) e_q` (`TauCeti.exists_twistedDifferential_homotopy_of_acyclic`). It is
  built index by index, lifting through the differential by projectivity. It is only `R`-linear,
  not `A`-linear.
* **The tensor product.** Mathlib's `MonoidAlgebra.tensorEquiv` identifies
  `(P → R[G]) ⊗[R] (Q → R[H])` with `P × Q → R[G × H]`, carrying the Koszul differential
  `D_a ⊗ 1 + τ ⊗ D_b`, for the Koszul twist `τ` of the grading of `P → R[G]` with `x` in degree
  `-ind x`, to the twisted differential of the tensor matrix. Tensoring the contraction of the
  second factor with the first (`TauCeti.LinearContraction.lTensor`) contracts the tensor product
  onto `(P → R[G]) ⊗[R] R`, where the twisted differential of `a` is acyclic away from `q`, and a
  cycle whose projection is a boundary is a boundary
  (`TauCeti.LinearContraction.exists_dM_eq_of_proj_eq_dN`).

Only the second factor needs the homotopy; the first needs only its grading and acyclicity.

## Main definitions

* `TauCeti.monoidAlgebraTensorMatrix`: the matrix over `R[G × H]` of the Koszul tensor product.

## Main results

* `TauCeti.exists_twistedDifferential_homotopy_of_acyclic`: a complex over an `R`-projective
  algebra that is acyclic away from a generator of minimal index contracts onto it.
* `TauCeti.exists_twistedDifferential_monoidAlgebraTensorMatrix_eq`: the tensor matrix of two
  matrices acyclic away from their minima is acyclic away from the pair of minima.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* C. Weibel, *An Introduction to Homological Algebra*, Section 2.7, for the tensor product of
  complexes and its Koszul sign.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

/-! ### A contracting homotopy from acyclicity -/

section Homotopy

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {P : Type*} [Fintype P]

/-- With coefficients in `A` itself, trivially graded and with zero differential, the twisted
differential of a matrix is right multiplication by it. -/
private theorem twistedDifferential_trivialGrading_zero_apply (a : P → P → A) (v : P → A) (y : P) :
    twistedDifferential a (trivialGrading R A) 0 v y = ∑ x, v x * a x y := by
  simp

/-- The projection of `P → A` onto the families supported in index `k`. -/
private def indexProj (ind : P → ℤ) (k : ℤ) : (P → A) →ₗ[R] (P → A) :=
  LinearMap.pi fun x ↦ if ind x = k then LinearMap.proj x else 0

omit [Fintype P] in
private theorem indexProj_apply (ind : P → ℤ) (k : ℤ) (v : P → A) (x : P) :
    indexProj (R := R) ind k v x = if ind x = k then v x else 0 := by
  simp only [indexProj, LinearMap.pi_apply]
  split_ifs <;> simp

omit [Fintype P] in
private theorem indexProj_indexProj_self (ind : P → ℤ) (k : ℤ) (v : P → A) :
    indexProj (R := R) ind k (indexProj (R := R) ind k v) = indexProj (R := R) ind k v := by
  funext x
  simp only [indexProj_apply]
  split_ifs <;> rfl

omit [Fintype P] in
private theorem indexProj_indexProj_of_ne (ind : P → ℤ) {j k : ℤ} (hjk : j ≠ k) (v : P → A) :
    indexProj (R := R) ind k (indexProj (R := R) ind j v) = 0 := by
  funext x
  simp only [indexProj_apply, Pi.zero_apply]
  split_ifs with h₁ h₂ <;> first | rfl | omega

private theorem sum_indexProj (ind : P → ℤ) (v : P → A) :
    ∑ k ∈ Finset.univ.image ind, indexProj (R := R) ind k v = v := by
  funext x
  simp only [Finset.sum_apply, indexProj_apply]
  rw [Finset.sum_ite_eq]
  simp

variable {ind : P → ℤ} {a : P → P → A}

/-- The twisted differential of a matrix with entries only from a generator to one of index one
less maps families of index `k` to families of index `k - 1`. -/
private theorem twistedDifferential_indexProj (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) (k : ℤ)
    (v : P → A) :
    twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind k v) =
      indexProj (R := R) ind (k - 1) (twistedDifferential a (trivialGrading R A) 0 v) := by
  funext y
  simp only [twistedDifferential_trivialGrading_zero_apply, indexProj_apply, ite_mul, zero_mul]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [hgr x y (by omega), mul_zero]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · rw [hgr x y (by omega), mul_zero]
    · rfl

private theorem twistedDifferential_twistedDifferential (hsq : ∀ x z, ∑ y, a x y * a y z = 0)
    (v : P → A) :
    twistedDifferential a (trivialGrading R A) 0 (twistedDifferential a (trivialGrading R A) 0 v) =
      0 := by
  funext z
  simp only [twistedDifferential_trivialGrading_zero_apply, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hsq, mul_zero, Finset.sum_const_zero]

omit [Fintype P] in
private theorem indexProj_eq_zero_of_lt {q : P} (hq : ∀ x, ind q ≤ ind x) {k : ℤ} (hk : k < ind q)
    (v : P → A) : indexProj (R := R) ind k v = 0 := by
  funext x
  simp only [indexProj_apply, Pi.zero_apply]
  split_ifs with hx
  · have := hq x
    omega
  · rfl

variable [DecidableEq P]

private theorem twistedDifferential_single_one (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) :
    twistedDifferential a (trivialGrading R A) 0 (Pi.single q 1) = 0 := by
  funext y
  simp only [twistedDifferential_trivialGrading_zero_apply, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
  exact hgr q y fun h ↦ by have := hq y; omega

/-- `h` raises the index by one, and satisfies `D h + h D = id - ε(· q) e_q` on the families of
every index below `n`. -/
private def IsPartialHomotopy (ε : A →ₐ[R] R) (ind : P → ℤ) (a : P → P → A) (q : P)
    (h : (P → A) →ₗ[R] (P → A)) (n : ℤ) : Prop :=
  (∀ k v, indexProj (R := R) ind (k + 1) (h (indexProj (R := R) ind k v)) =
    h (indexProj (R := R) ind k v)) ∧
  ∀ k, k < n → ∀ v, twistedDifferential a (trivialGrading R A) 0 (h (indexProj (R := R) ind k v)) +
      h (twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind k v)) =
    indexProj (R := R) ind k v - (ε (indexProj (R := R) ind k v q) • Pi.single q 1 : P → A)

/-- A map raising the index by one has no component at a generator of minimal index. -/
private theorem IsPartialHomotopy.apply_indexProj_apply_eq_zero {ε : A →ₐ[R] R} {q : P}
    {h : (P → A) →ₗ[R] (P → A)} {n : ℤ} (hh : IsPartialHomotopy ε ind a q h n)
    (hq : ∀ x, ind q ≤ ind x) (j : ℤ) (v : P → A) : h (indexProj (R := R) ind j v) q = 0 := by
  rw [← hh.1 j v, indexProj_apply]
  split_ifs with hj
  · rw [indexProj_eq_zero_of_lt hq (by omega), map_zero, Pi.zero_apply]
  · rfl

/-- The obstruction to extending a partial homotopy to index `n` is a boundary: on families of
index `n`, `id - h D - ε(· q) e_q` takes values that are cycles of augmentation zero at `q`. -/
private theorem IsPartialHomotopy.exists_twistedDifferential_eq {ε : A →ₐ[R] R}
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) (hsq : ∀ x z, ∑ y, a x y * a y z = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) (hm : ∀ x, ε (a x q) = 0)
    (hres : ∀ v : P → A, twistedDifferential a (trivialGrading R A) 0 v = 0 → ε (v q) = 0 →
      ∃ w, twistedDifferential a (trivialGrading R A) 0 w = v)
    {h : (P → A) →ₗ[R] (P → A)} {n : ℤ} (hh : IsPartialHomotopy ε ind a q h n) (v : P → A) :
    ∃ w, twistedDifferential a (trivialGrading R A) 0 w =
      indexProj (R := R) ind n v -
        h (twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind n v)) -
        (ε (indexProj (R := R) ind n v q) • Pi.single q 1 : P → A) := by
  set D := twistedDifferential a (trivialGrading R A) (0 : A →ₗ[R] A)
  have hεD : ∀ w, ε (D w q) = 0 := fun w ↦ by
    simp [D, hm]
  -- `D (h (D (p n v))) = D (p n v)`, by the homotopy equation in index `n - 1`.
  have hhD := hh.2 (n - 1) (by omega) (D v)
  rw [twistedDifferential_indexProj hgr (n - 1), twistedDifferential_twistedDifferential hsq,
    map_zero, map_zero, add_zero, ← twistedDifferential_indexProj hgr, hεD, zero_smul,
    sub_zero] at hhD
  refine hres _ ?_ ?_
  · rw [map_sub, map_sub, hhD, map_smul, twistedDifferential_single_one hgr hq, smul_zero,
      sub_self, sub_zero]
  · rw [Pi.sub_apply, Pi.sub_apply, twistedDifferential_indexProj hgr,
      hh.apply_indexProj_apply_eq_zero hq]
    simp

/-- Replacing `h` on index `n` by a lift `l` of the obstruction, cut down to index `n + 1`, extends
the partial homotopy to index `n`. -/
private theorem IsPartialHomotopy.succ {ε : A →ₐ[R] R} (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0)
    {q : P} {h : (P → A) →ₗ[R] (P → A)} {n : ℤ} (hh : IsPartialHomotopy ε ind a q h n)
    (l : (P → A) →ₗ[R] (P → A))
    (hl : ∀ v, twistedDifferential a (trivialGrading R A) 0 (l v) =
      indexProj (R := R) ind n v -
        h (twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind n v)) -
        (ε (indexProj (R := R) ind n v q) • Pi.single q 1 : P → A)) :
    IsPartialHomotopy ε ind a q (h ∘ₗ (LinearMap.id - indexProj (R := R) ind n) +
      indexProj (R := R) ind (n + 1) ∘ₗ l ∘ₗ indexProj (R := R) ind n) (n + 1) := by
  set p : ℤ → (P → A) →ₗ[R] (P → A) := indexProj (R := R) ind
  have hDp := twistedDifferential_indexProj (R := R) hgr
  set h' := h ∘ₗ (LinearMap.id - p n) + p (n + 1) ∘ₗ l ∘ₗ p n
  have hne : ∀ j v, j ≠ n → h' (p j v) = h (p j v) := fun j v hj ↦ by
    simp [h', p, indexProj_indexProj_of_ne _ hj]
  have hn : ∀ v, h' (p n v) = p (n + 1) (l (p n v)) := fun v ↦ by
    simp [h', p, indexProj_indexProj_self]
  -- The lift takes values of index `n`, since the obstruction does.
  have hpl : ∀ v, p n (twistedDifferential a (trivialGrading R A) 0 (l (p n v))) =
      twistedDifferential a (trivialGrading R A) 0 (l (p n v)) := fun v ↦ by
    have hraise := hh.1 (n - 1) (twistedDifferential a (trivialGrading R A) 0 v)
    rw [sub_add_cancel] at hraise
    rw [hl, indexProj_indexProj_self, map_sub, map_sub, indexProj_indexProj_self, hDp, hraise]
    congr 1
    funext x
    simp only [p, indexProj_apply, Pi.smul_apply, Pi.single_apply]
    by_cases hx : x = q
    · subst hx
      split_ifs <;> simp
    · simp [hx]
  refine ⟨fun j v ↦ ?_, fun j hj v ↦ ?_⟩
  · by_cases hj : j = n
    · subst hj
      rw [hn, indexProj_indexProj_self]
    · rw [hne j v hj, hh.1]
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hj) with hj' | rfl
    · rw [hne j v hj'.ne, hDp, hne (j - 1) _ (by omega), ← hDp]
      exact hh.2 j hj' v
    · rw [hn, hDp, add_sub_cancel_right, hpl, hl, indexProj_indexProj_self, hDp,
        hne (j - 1) _ (by omega)]
      abel

/-- **A contracting homotopy from acyclicity away from the minimum.** Let `A` be an `R`-algebra,
projective as an `R`-module, with an augmentation `ε`, and `a` a matrix on a finite set `P` graded
by `ind`, with entries only from a generator to one of index one less and squaring to zero. Let `q`
be a generator of minimal index, at which every entry `a x q` has augmentation zero, and suppose
that the twisted differential `D` of `a` on `P → A` is acyclic away from `q`: every cycle whose
coefficient at `q` has augmentation zero is a boundary. Then `P → A` contracts onto `q`: there is
an `R`-linear map `h`, raising the index by one, with `D h + h D = id - ε(· q) e_q`. -/
theorem exists_twistedDifferential_homotopy_of_acyclic [Module.Projective R A] (ε : A →ₐ[R] R)
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) (hsq : ∀ x z, ∑ y, a x y * a y z = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) (hm : ∀ x, ε (a x q) = 0)
    (hres : ∀ v : P → A, twistedDifferential a (trivialGrading R A) 0 v = 0 → ε (v q) = 0 →
      ∃ w, twistedDifferential a (trivialGrading R A) 0 w = v) :
    ∃ h : (P → A) →ₗ[R] (P → A),
      (∀ v, twistedDifferential a (trivialGrading R A) 0 (h v) +
          h (twistedDifferential a (trivialGrading R A) 0 v) =
        v - (ε (v q) • Pi.single q 1 : P → A)) ∧
      ∀ k (v : P → A), (∀ x, ind x ≠ k → v x = 0) → ∀ x, ind x ≠ k + 1 → h v x = 0 := by
  set D := twistedDifferential a (trivialGrading R A) (0 : A →ₗ[R] A)
  set p : ℤ → (P → A) →ₗ[R] (P → A) := indexProj (R := R) ind
  set π : (P → A) →ₗ[R] (P → A) :=
    LinearMap.toSpanSingleton R (P → A) (Pi.single q 1) ∘ₗ ε.toLinearMap ∘ₗ LinearMap.proj q
  -- Extend the homotopy index by index, starting from `0` below the minimal index.
  have step : ∀ m : ℕ, ∃ h, IsPartialHomotopy ε ind a q h (ind q + m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun k v ↦ by simp, fun k hk v ↦ ?_⟩
      rw [indexProj_eq_zero_of_lt hq (by omega)]
      simp
    | succ m ih =>
      obtain ⟨h, hh⟩ := ih
      have hrange := hh.exists_twistedDifferential_eq hgr hsq hq hm hres
      obtain ⟨l, hl⟩ := Module.projective_lifting_property D.rangeRestrict
        (((LinearMap.id - h ∘ₗ D - π) ∘ₗ p (ind q + m)).codRestrict (LinearMap.range D)
          fun v ↦ by obtain ⟨w, hw⟩ := hrange v; exact ⟨w, by simpa [π, p] using hw⟩)
        (LinearMap.surjective_rangeRestrict D)
      refine ⟨h ∘ₗ (LinearMap.id - p (ind q + m)) + p (ind q + m + 1) ∘ₗ l ∘ₗ p (ind q + m), ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact hh.succ hgr l fun v ↦ congrArg Subtype.val (LinearMap.congr_fun hl v)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ x, ind x < ind q + m := ⟨∑ x, (ind x - ind q).toNat + 1, fun x ↦ by
    have := Finset.single_le_sum (f := fun x ↦ (ind x - ind q).toNat) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ x)
    have : ((ind x - ind q).toNat : ℤ) ≤ ((∑ x, (ind x - ind q).toNat : ℕ) : ℤ) := by
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_one]
    omega⟩
  obtain ⟨h, hh⟩ := step m
  refine ⟨h, fun v ↦ ?_, fun k v hv x hx ↦ ?_⟩
  · -- Both sides are linear in `v`, which is the sum of its parts of each index.
    set T := D ∘ₗ h + h ∘ₗ D - (LinearMap.id - π)
    have hT : T v = 0 := by
      rw [← sum_indexProj (R := R) ind v, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      simpa [T, π, sub_eq_zero] using hh.2 _ (hm x) v
    simpa [T, π, sub_eq_zero] using hT
  · have hpv : p k v = v := by
      funext y
      simp only [p, indexProj_apply]
      split_ifs with hy
      · rfl
      · exact (hv y hy).symm
    rw [← hpv, ← hh.1 k v]
    simp [indexProj_apply, hx]

end Homotopy

/-! ### Products over group algebras -/

section Product

open _root_.MonoidAlgebra

variable {R : Type*} [CommRing R] {G H : Type*} [Monoid G] [Monoid H]
  {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- **The matrix of the Koszul tensor product** of a matrix `a` over `R[G]` on `P`, graded by
`ind`, and a matrix `b` over `R[H]` on `Q`. It is the matrix over `R[G × H]` on `P × Q` whose entry
from `(x, y)` to `(x', y)` is `a x x'`, read through `G → G × H`, whose entry from `(x, y)` to
`(x, y')` is `(-1) ^ ind x • b y y'`, read through `H → G × H`, and whose other entries vanish;
on the diagonal the two contributions add. Its twisted complex is the tensor product of those of
`a` and `b` with the Koszul sign. -/
def monoidAlgebraTensorMatrix (ind : P → ℤ) (a : P → P → MonoidAlgebra R G)
    (b : Q → Q → MonoidAlgebra R H) : P × Q → P × Q → MonoidAlgebra R (G × H) :=
  fun x y ↦ (if x.2 = y.2 then mapDomainRingHom R (MonoidHom.inl G H) (a x.1 y.1) else 0) +
    if x.1 = y.1 then (ind x.1).negOnePow • mapDomainRingHom R (MonoidHom.inr G H) (b x.2 y.2)
    else 0

omit [Fintype P] [Fintype Q] in
theorem monoidAlgebraTensorMatrix_apply (ind : P → ℤ) (a : P → P → MonoidAlgebra R G)
    (b : Q → Q → MonoidAlgebra R H) (x y : P × Q) :
    monoidAlgebraTensorMatrix ind a b x y =
      (if x.2 = y.2 then mapDomainRingHom R (MonoidHom.inl G H) (a x.1 y.1) else 0) +
        if x.1 = y.1 then (ind x.1).negOnePow • mapDomainRingHom R (MonoidHom.inr G H) (b x.2 y.2)
        else 0 :=
  (rfl)

variable (R G H P Q) in
/-- `(P → R[G]) ⊗[R] (Q → R[H]) ≃ (P × Q → R[G × H])`, through Mathlib's
`MonoidAlgebra.tensorEquiv`. -/
private def piTensorEquiv :
    (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H) ≃ₗ[R] (P × Q → MonoidAlgebra R (G × H)) :=
  TensorProduct.piLeft R _ (fun _ : P ↦ MonoidAlgebra R G) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ TensorProduct.piRight R R _ _ ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ tensorEquiv R) ≪≫ₗ
    (LinearEquiv.curry R _ P Q).symm

omit [Monoid G] [Monoid H] in
private theorem piTensorEquiv_tmul (v : P → MonoidAlgebra R G) (w : Q → MonoidAlgebra R H)
    (x : P × Q) : piTensorEquiv R G H P Q (v ⊗ₜ w) x = tensorEquiv R (v x.1 ⊗ₜ w x.2) := by
  obtain ⟨x, y⟩ := x
  simp [piTensorEquiv, Function.uncurry, piRightHom_tmul]

variable (R G) in
/-- The grading of `P → R[G]` with the generator `x` in degree `-ind x`. -/
private abbrev twistedGrading (ind : P → ℤ) : InternalGrading R (P → MonoidAlgebra R G) ℤ :=
  InternalGrading.ofDecomposition (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind)

omit [DecidableEq P] in
/-- The Koszul twist of that grading is the sign `(-1) ^ ind`. -/
private theorem koszulTwist_twistedGrading_apply (ind : P → ℤ) (v : P → MonoidAlgebra R G)
    (x : P) : (twistedGrading R G ind).koszulTwist 1 v x = (ind x).negOnePow • v x := by
  classical
  have hmem : ∀ y, (Pi.single y (v y) : P → MonoidAlgebra R G) ∈
      twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind (-ind y) := fun y ↦ by
    rw [mem_twistedTotalGrading_iff]
    intro x
    by_cases hx : x = y
    · subst hx
      simp
    · simp [hx]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single x (fun y _ hy ↦ ?_) (by simp)]
  · rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hmem x), Int.negOnePow_neg]
    simp
  · rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hmem y)]
    simp [Ne.symm hy]

omit [DecidableEq P] in
/-- The twisted differential of a matrix with entries only from a generator to one of index one
less raises the degree of `twistedGrading` by one. -/
private theorem isHomogeneous_twistedDifferential {ind : P → ℤ} {a : P → P → MonoidAlgebra R G}
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) :
    LinearMap.IsHomogeneous (twistedDifferential a (trivialGrading R (MonoidAlgebra R G)) 0)
      (twistedGrading R G ind).piece (twistedGrading R G ind).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro n v hv
  rw [InternalGrading.ofDecomposition_piece] at hv ⊢
  refine twistedDifferential_mem_twistedTotalGrading (𝒜 := trivialGrading R (MonoidAlgebra R G)) a 0
    (fun x y ↦ ?_)
    (LinearMap.isHomogeneous_zero _ _ _) hv
  rw [mem_trivialGrading_iff]
  by_cases hxy : ind y + 1 = ind x
  · exact Or.inl (by omega)
  · exact Or.inr (hgr x y hxy)

/-- Under `piTensorEquiv`, the Koszul differential of the tensor product is the twisted
differential of the tensor matrix. -/
private theorem piTensorEquiv_rTensor_add_map (ind : P → ℤ) (a : P → P → MonoidAlgebra R G)
    (b : Q → Q → MonoidAlgebra R H)
    (z : (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) :
    piTensorEquiv R G H P Q
        (((twistedDifferential a (trivialGrading R _) 0).rTensor _ +
          TensorProduct.map ((twistedGrading R G ind).koszulTwist 1)
            (twistedDifferential b (trivialGrading R _) 0) :
          _ →ₗ[R] (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) z) =
      twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0
        (piTensorEquiv R G H P Q z) := by
  suffices h : (piTensorEquiv R G H P Q).toLinearMap ∘ₗ
      ((twistedDifferential a (trivialGrading R _) 0).rTensor _ +
        TensorProduct.map ((twistedGrading R G ind).koszulTwist 1)
          (twistedDifferential b (trivialGrading R _) 0)) =
      twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0 ∘ₗ
        (piTensorEquiv R G H P Q).toLinearMap from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun v w ↦ funext fun ⟨x', y'⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul, map_tmul,
    map_add, Pi.add_apply, LinearEquiv.coe_toLinearMap, piTensorEquiv_tmul,
    twistedDifferential_trivialGrading_zero_apply, koszulTwist_twistedGrading_apply,
    Fintype.sum_prod_type, monoidAlgebraTensorMatrix_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun x y ↦ if x = x' then _ else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, tensorEquiv_tmul]
  congr 1
  · rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, mul_assoc, mul_assoc, (commute_mapDomainRingHom_inl_inr _ _).eq]
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Units.smul_def, map_zsmul, map_mul, smul_mul_assoc, mul_smul_comm, Units.smul_def,
      mul_assoc]

/-- Under `piTensorEquiv`, the augmentation at `(q, q')` is the product of the augmentations at `q`
and at `q'`. -/
private theorem augmentation_piTensorEquiv (q : P) (q' : Q)
    (z : (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) :
    augmentation R (G × H) (piTensorEquiv R G H P Q z (q, q')) =
      augmentation R G (TensorProduct.rid R _
        ((augmentationLinearMap R H ∘ₗ LinearMap.proj q').lTensor _ z) q) := by
  suffices h : augmentationLinearMap R (G × H) ∘ₗ LinearMap.proj (q, q') ∘ₗ
      (piTensorEquiv R G H P Q).toLinearMap =
      augmentationLinearMap R G ∘ₗ LinearMap.proj q ∘ₗ (TensorProduct.rid R _).toLinearMap ∘ₗ
        (augmentationLinearMap R H ∘ₗ LinearMap.proj q').lTensor _ by
    simpa using LinearMap.congr_fun h z
  refine TensorProduct.ext' fun v w ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_proj,
    Function.eval, piTensorEquiv_tmul, tensorEquiv_tmul, augmentationLinearMap_apply, map_mul,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Pi.smul_apply, augmentation_smul]
  rw [← RingHom.comp_apply, augmentation_comp_mapDomainRingHom, ← RingHom.comp_apply,
    augmentation_comp_mapDomainRingHom, mul_comm]

/-- **Acyclicity away from the minimum passes to the Koszul tensor product.** Let `a` be a matrix
over `R[G]` on a finite set `P` graded by `ind`, with entries only from a generator to one of index
one less, whose twisted complex is acyclic away from `q`: every cycle whose coefficient at `q` has
augmentation zero is a boundary. Let `b` be a matrix over `R[H]` on a finite set `Q` graded by
`ind'`, with entries only from a generator to one of index one less and squaring to zero, `q'` a
generator of minimal index, at which every entry `b y q'` has augmentation zero, and suppose that
its twisted complex is acyclic away from `q'`. Then the twisted complex of the tensor matrix
(`TauCeti.monoidAlgebraTensorMatrix`) over `R[G × H]` is acyclic away from `(q, q')`. -/
theorem exists_twistedDifferential_monoidAlgebraTensorMatrix_eq {ind : P → ℤ} {ind' : Q → ℤ}
    {a : P → P → MonoidAlgebra R G} {b : Q → Q → MonoidAlgebra R H}
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) {q : P}
    (ha : ∀ v : P → MonoidAlgebra R G, twistedDifferential a (trivialGrading R _) 0 v = 0 →
      augmentation R G (v q) = 0 → ∃ w, twistedDifferential a (trivialGrading R _) 0 w = v)
    (hgr' : ∀ x y, ind' y + 1 ≠ ind' x → b x y = 0) (hsq' : ∀ x z, ∑ y, b x y * b y z = 0)
    {q' : Q} (hq' : ∀ y, ind' q' ≤ ind' y) (hm' : ∀ y, augmentation R H (b y q') = 0)
    (hb : ∀ w : Q → MonoidAlgebra R H, twistedDifferential b (trivialGrading R _) 0 w = 0 →
      augmentation R H (w q') = 0 → ∃ w', twistedDifferential b (trivialGrading R _) 0 w' = w)
    (v : P × Q → MonoidAlgebra R (G × H))
    (hv : twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0 v = 0)
    (hvq : augmentation R (G × H) (v (q, q')) = 0) :
    ∃ w, twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0 w = v := by
  set Da := twistedDifferential a (trivialGrading R (MonoidAlgebra R G)) 0
  set Db := twistedDifferential b (trivialGrading R (MonoidAlgebra R H)) 0
  -- The contraction of the second factor onto `R`, from the augmentation as an algebra map.
  set ε : MonoidAlgebra R H →ₐ[R] R := lift R R H 1
  have hε : ∀ p, ε p = augmentation R H p := fun p ↦ by simp [ε, lift_one_apply]
  obtain ⟨h, hh, -⟩ := exists_twistedDifferential_homotopy_of_acyclic ε hgr' hsq' hq'
    (by simpa [hε] using hm') (by simpa [hε] using hb)
  let c : LinearContraction Db (0 : Module.End R R) :=
    { incl := LinearMap.toSpanSingleton R _ (Pi.single q' 1)
      proj := augmentationLinearMap R H ∘ₗ LinearMap.proj q'
      homotopy := h
      dM_comp_incl := LinearMap.ext_ring (by simp [Db, twistedDifferential_single_one hgr' hq'])
      proj_comp_dM := LinearMap.ext fun w ↦ by simp [Db, hm']
      proj_comp_incl := LinearMap.ext_ring (by simp)
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun w ↦ by simpa [hε] using hh w }
  -- Tensored with the first factor, it contracts the tensor product onto `(P → R[G]) ⊗ R`.
  set c' := c.lTensor (isHomogeneous_twistedDifferential (R := R) hgr)
  set e := piTensorEquiv R G H P Q
  have hrid : ∀ y, TensorProduct.rid R _
      ((Da.rTensor R + TensorProduct.map ((twistedGrading R G ind).koszulTwist 1) 0 :
        (P → MonoidAlgebra R G) ⊗[R] R →ₗ[R] (P → MonoidAlgebra R G) ⊗[R] R) y) =
      Da (TensorProduct.rid R _ y) := by
    have : (TensorProduct.rid R (P → MonoidAlgebra R G)).toLinearMap ∘ₗ
        (Da.rTensor R + TensorProduct.map ((twistedGrading R G ind).koszulTwist 1) 0) =
        Da ∘ₗ (TensorProduct.rid R (P → MonoidAlgebra R G)).toLinearMap :=
      TensorProduct.ext' fun u r ↦ by simp
    exact LinearMap.congr_fun this
  have hx : (Da.rTensor _ + TensorProduct.map ((twistedGrading R G ind).koszulTwist 1) Db :
      (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H) →ₗ[R]
        (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) (e.symm v) = 0 :=
    e.injective (by rw [piTensorEquiv_rTensor_add_map, LinearEquiv.apply_symm_apply, hv, map_zero])
  -- The projection of `e⁻¹ v` is, through `rid`, a cycle of `a` of augmentation zero at `q`.
  obtain ⟨w, hw⟩ := ha (TensorProduct.rid R _ (c'.proj (e.symm v)))
    (by rw [← hrid, ← c'.proj_dM_apply, hx, map_zero, map_zero])
    (by
      rw [← hvq, ← LinearEquiv.apply_symm_apply e v, augmentation_piTensorEquiv,
        LinearEquiv.apply_symm_apply]
      simp only [c', c, LinearContraction.lTensor_proj])
  obtain ⟨z', hz'⟩ := c'.exists_dM_eq_of_proj_eq_dN hx (y := (TensorProduct.rid R _).symm w)
    ((TensorProduct.rid R _).injective (by rw [hrid, LinearEquiv.apply_symm_apply, hw]))
  exact ⟨e z', by rw [← piTensorEquiv_rTensor_add_map, hz', LinearEquiv.apply_symm_apply]⟩

end Product

end TauCeti
