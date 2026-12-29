/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.RingTheory.LocalRing.Specialization

/-!
# The projection onto the eigenspace of an isolated root

Let `f` be an endomorphism of a module over a commutative ring, let `a` be a scalar and `q` a
polynomial with `q(a)` a unit. If `f` is killed by `(X - a) * q`, then `q(a)⁻¹ q(f)` is the
projection onto the `a`-eigenspace of `f` along the kernel of `q(f)`. We call it the projection of
the isolated root `a` (`Module.End.isolatedRootProjection f a q`).

Only the value `q(a)` is inverted. For `q = (X - b) (X - c) (X - d)` it is
`(a - b) (a - c) (a - d)`, so `b`, `c` and `d` may coincide. The projection kills the generalized
eigenspaces of the roots of `q`, up to their multiplicities in `q`, and `f` need not be
diagonalizable.

Over a field, let `f` act on a finite-dimensional space with characteristic polynomial
`(X - a) * q`, where `q(a) ≠ 0`. Then the `a`-eigenspace is a line. A linear map `l` with
`l ∘ f = a • l` does not change when it is composed with the projection, so the projection does not
kill a vector on which `l` is nonzero. Hence it carries every nonzero subspace on which `l` is
injective isomorphically onto the `a`-eigenspace. No condition on the roots of `q` other than
`q(a) ≠ 0` is needed.

On a module with finitely many elements, the projection onto a maximal generalized eigenspace is
`Module.End.maxGenEigenspaceProjection`, built from a limit of powers of `f - a`. The formula here
is for modules of any size, such as vector spaces over fields of characteristic zero.

## Main definitions

* `Module.End.isolatedRootProjection f a q`: the endomorphism `q(a)⁻¹ q(f)`.

## Main results

* `Module.End.isProj_isolatedRootProjection`, `Module.End.ker_isolatedRootProjection`: it is a
  projection onto the `a`-eigenspace, with kernel the kernel of `q(f)`.
* `Module.End.genEigenspace_le_ker_isolatedRootProjection`: it kills the generalized eigenspace of
  `b` of exponent `n` when `(X - b) ^ n` divides `q`.
* `Module.End.comp_isolatedRootProjection`: `l ∘ q(a)⁻¹ q(f) = l` when `l ∘ f = a • l`.
* `Module.End.finrank_eigenspace_eq_one_of_charpoly_eq_X_sub_C_mul`: the eigenspace of a simple
  root of the characteristic polynomial is a line.
* `Module.End.free_eigenspace_of_isRoot_charpoly`,
  `Module.End.finrank_eigenspace_eq_one_of_isRoot_charpoly`: over a local ring, the eigenspace of a
  root of the characteristic polynomial at which the derivative is a unit is free of rank one, so
  it is isomorphic to the ring (`Module.End.nonempty_eigenspace_linearEquiv_of_isRoot_charpoly`).
* `Module.End.bijOn_isolatedRootProjection`: the projection maps a nonzero subspace on which such an
  `l` is injective bijectively onto the `a`-eigenspace.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Lemma 5.1.5.2, where the roots of `q` are distinct.
-/

public section

open Polynomial

namespace Module.End

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : End R M} {a b : R} {q : R[X]}

/-- **The projection of an isolated root**: the endomorphism `q(a)⁻¹ q(f)`. If `q(a)` is a unit and
`f` is killed by `(X - a) * q`, it is the projection onto the `a`-eigenspace of `f` along the kernel
of `q(f)`. If `q(a)` is not a unit it is `0`. -/
noncomputable def isolatedRootProjection (f : End R M) (a : R) (q : R[X]) : End R M :=
  Ring.inverse (q.eval a) • aeval f q

theorem isolatedRootProjection_def (f : End R M) (a : R) (q : R[X]) :
    f.isolatedRootProjection a q = Ring.inverse (q.eval a) • aeval f q :=
  (rfl)

/-- On an eigenvector of eigenvalue `b`, the projection is multiplication by `q(a)⁻¹ q(b)`. -/
theorem isolatedRootProjection_apply_of_mem_eigenspace {x : M} (hx : x ∈ f.eigenspace b) :
    f.isolatedRootProjection a q x = (Ring.inverse (q.eval a) * q.eval b) • x := by
  rw [isolatedRootProjection_def, LinearMap.smul_apply,
    aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.1 hx), smul_smul]

/-- If `q(a)` is a unit, the kernel of `q(a)⁻¹ q(f)` is the kernel of `q(f)`. -/
theorem ker_isolatedRootProjection (hq : IsUnit (q.eval a)) :
    LinearMap.ker (f.isolatedRootProjection a q) = LinearMap.ker (aeval f q) := by
  ext x
  rw [isolatedRootProjection_def, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.mem_ker,
    hq.ringInverse.smul_eq_zero]

/-- If `q(a)` is a unit and `f` is killed by `(X - a) * q`, then `q(a)⁻¹ q(f)` is a projection onto
the `a`-eigenspace of `f`. -/
theorem isProj_isolatedRootProjection (hq : IsUnit (q.eval a))
    (hf : aeval f ((X - C a) * q) = 0) :
    LinearMap.IsProj (f.eigenspace a) (f.isolatedRootProjection a q) where
  map_mem x := by
    rw [isolatedRootProjection_def, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ (mem_eigenspace_iff.2 (sub_eq_zero.1 ?_))
    simpa using LinearMap.congr_fun hf x
  map_id x hx := by
    rw [isolatedRootProjection_apply_of_mem_eigenspace hx, Ring.inverse_mul_cancel _ hq, one_smul]

/-- The projection kills the generalized eigenspace of `b` of exponent `n` when `(X - b) ^ n`
divides `q`. -/
theorem genEigenspace_le_ker_isolatedRootProjection {n : ℕ} (hb : (X - C b) ^ n ∣ q) :
    f.genEigenspace b n ≤ LinearMap.ker (f.isolatedRootProjection a q) := fun x hx ↦ by
  rw [genEigenspace_nat_eq_ker_aeval, LinearMap.mem_ker] at hx
  rw [LinearMap.mem_ker, isolatedRootProjection_def, LinearMap.smul_apply,
    aeval_apply_eq_zero_of_dvd hb hx, smul_zero]

/-- If `q(a)` is a unit, a linear map `l` with `l ∘ f = a • l` does not change when it is composed
with the projection of the isolated root `a`. -/
theorem comp_isolatedRootProjection {N : Type*} [AddCommGroup N] [Module R N]
    (hq : IsUnit (q.eval a)) {l : M →ₗ[R] N} (hl : l ∘ₗ f = a • l) :
    l ∘ₗ f.isolatedRootProjection a q = l := by
  have h := aeval_comp_of_comp_eq (f := l) (g := f) (g₂ := algebraMap R (End R N) a)
    (by ext x; simpa using (LinearMap.congr_fun hl x).symm) q
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at h
  rw [isolatedRootProjection_def, LinearMap.comp_smul, ← h]
  ext x
  simp [smul_smul, Ring.inverse_mul_cancel _ hq]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {f : End K V} {a : K} {q : K[X]}

/-- If the characteristic polynomial of `f` is `(X - a) * q` with `q(a) ≠ 0`, then the
`a`-eigenspace of `f` is a line. -/
theorem finrank_eigenspace_eq_one_of_charpoly_eq_X_sub_C_mul (hf : f.charpoly = (X - C a) * q)
    (hq : q.eval a ≠ 0) : finrank K (f.eigenspace a) = 1 := by
  have h := LinearMap.finrank_ker_aeval_of_charpoly_eq_mul hf
    ((isCoprime_X_sub_C_iff_isUnit_eval q).2 hq.isUnit)
  rwa [natDegree_X_sub_C, ← pow_one (X - C a), ← genEigenspace_nat_eq_ker_aeval, Nat.cast_one] at h

/-- **Projecting a subspace to the eigenspace of an isolated root.** Let the characteristic
polynomial of `f` be `(X - a) * q` with `q(a) ≠ 0`, and let `l` be a linear map with
`l ∘ f = a • l`. If `l` is injective on a nonzero subspace `L`, the projection of the isolated root
`a` maps `L` bijectively onto the `a`-eigenspace of `f`. -/
theorem bijOn_isolatedRootProjection (hf : f.charpoly = (X - C a) * q) (hq : q.eval a ≠ 0)
    {N : Type*} [AddCommGroup N] [Module K N] {l : V →ₗ[K] N} (hl : l ∘ₗ f = a • l)
    {L : Submodule K V} (hL : L ≠ ⊥) (hLl : Set.InjOn l L) :
    Set.BijOn (f.isolatedRootProjection a q) L (f.eigenspace a) := by
  have hP := isProj_isolatedRootProjection hq.isUnit (hf ▸ f.aeval_self_charpoly)
  have hlP (x : V) : l (f.isolatedRootProjection a q x) = l x :=
    LinearMap.congr_fun (comp_isolatedRootProjection hq.isUnit hl) x
  refine ⟨fun x _ ↦ hP.map_mem x,
    fun x hx y hy hxy ↦ hLl hx hy (by rw [← hlP x, ← hlP y, hxy]), fun y hy ↦ ?_⟩
  -- The projection of a nonzero vector of `L` is nonzero, so it spans the eigenspace.
  obtain ⟨v, hvL, hv⟩ := L.exists_mem_ne_zero_of_ne_bot hL
  have hPv : (⟨_, hP.map_mem v⟩ : f.eigenspace a) ≠ 0 := fun h ↦ by
    have h0 : f.isolatedRootProjection a q v = 0 := congrArg Subtype.val h
    exact hv (hLl hvL L.zero_mem (by rw [← hlP v, h0]))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hPv).1
    (finrank_eigenspace_eq_one_of_charpoly_eq_X_sub_C_mul hf hq) ⟨y, hy⟩
  exact ⟨c • v, L.smul_mem c hvL, (map_smul _ c v).trans (congrArg Subtype.val hc)⟩

end Field

section LocalRing

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M] {f : End R M} {a : R}

/-- Over a local ring, the eigenspace of a root of the characteristic polynomial at which the
derivative is a unit is a free module. -/
theorem free_eigenspace_of_isRoot_charpoly (ha : f.charpoly.IsRoot a)
    (ha' : IsUnit (f.charpoly.derivative.eval a)) : Module.Free R (f.eigenspace a) := by
  have hq := mul_divByMonic_eq_iff_isRoot.2 ha
  rw [← eval_divByMonic_X_sub_C_self] at ha'
  exact (Submodule.finite_free_of_isCompl _
    (isProj_isolatedRootProjection ha' (hq.symm ▸ f.aeval_self_charpoly)).isCompl).2

/-- **The eigenspace of a simple root is a line over a local ring.** If `a` is a root of the
characteristic polynomial of `f` at which its derivative is a unit, the `a`-eigenspace of `f` has
rank one. -/
theorem finrank_eigenspace_eq_one_of_isRoot_charpoly (ha : f.charpoly.IsRoot a)
    (ha' : IsUnit (f.charpoly.derivative.eval a)) : finrank R (f.eigenspace a) = 1 := by
  obtain ⟨q, hq, hqa⟩ : ∃ q : R[X], f.charpoly = (X - C a) * q ∧ IsUnit (q.eval a) :=
    ⟨_, (mul_divByMonic_eq_iff_isRoot.2 ha).symm, by rwa [eval_divByMonic_X_sub_C_self]⟩
  let k := IsLocalRing.ResidueField R
  let g : End k (TensorProduct R k M) := f.baseChange k
  -- The projection onto the eigenspace reduces to the projection for the reduction `g` of `f`.
  have hE := isProj_isolatedRootProjection hqa (hq ▸ f.aeval_self_charpoly)
  have hg : g.charpoly = (X - C (algebraMap R k a)) * q.map (algebraMap R k) := by
    rw [LinearMap.charpoly_baseChange, hq]
    simp
  have hqk : (q.map (algebraMap R k)).eval (algebraMap R k a) = algebraMap R k (q.eval a) :=
    eval_map_apply _ _
  have hgE := isProj_isolatedRootProjection (hqk ▸ hqa.map (algebraMap R k))
    (hg ▸ g.aeval_self_charpoly)
  have hinv : Ring.inverse (algebraMap R k (q.eval a)) =
      algebraMap R k (Ring.inverse (q.eval a)) := by
    obtain ⟨u, hu⟩ := hqa
    rw [← hu, Ring.inverse_unit]
    exact Ring.inverse_unit (Units.map (algebraMap R k : R →* k) u)
  have hbc : (f.isolatedRootProjection a q).baseChange k =
      g.isolatedRootProjection (algebraMap R k a) (q.map (algebraMap R k)) := by
    rw [isolatedRootProjection_def, isolatedRootProjection_def, LinearMap.baseChange_smul,
      baseChange_aeval, aeval_map_algebraMap, hqk, hinv, algebraMap_smul]
  rw [← hE.range, ← LinearMap.IsIdempotentElem.finrank_range_baseChange hE.isIdempotentElem k, hbc,
    hgE.range]
  exact finrank_eigenspace_eq_one_of_charpoly_eq_X_sub_C_mul hg
    (hqk ▸ (hqa.map (algebraMap R k)).ne_zero)

/-- Over a local ring, the eigenspace of a root of the characteristic polynomial at which the
derivative is a unit is isomorphic to the ring. -/
theorem nonempty_eigenspace_linearEquiv_of_isRoot_charpoly (ha : f.charpoly.IsRoot a)
    (ha' : IsUnit (f.charpoly.derivative.eval a)) : Nonempty (f.eigenspace a ≃ₗ[R] R) := by
  have := free_eigenspace_of_isRoot_charpoly ha ha'
  have h1 := finrank_eigenspace_eq_one_of_isRoot_charpoly ha ha'
  have : Module.Finite R (f.eigenspace a) := Module.finite_of_finrank_pos (h1 ▸ Nat.one_pos)
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [h1, finrank_self])⟩

end LocalRing

end Module.End
