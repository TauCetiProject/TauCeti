/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple.Basic

/-!
# Joint eigenvectors of operators that commute with their adjoints

Let `B` be a sesquilinear form on a vector space `V` over a field `K` with an involution `star`,
which is *definite* in the weak sense that `B y y = 0` only for `y = 0`, and let `T`, `T'` be
endomorphisms of `V` with `B (T y) z = B y (T' z)` that commute. Then every vector killed by a
power of `T' - c` is an eigenvector of `T` with eigenvalue `star c`. In finite dimension over an
algebraically closed field the generalized eigenspaces of `T'` span `V`, so `T` is
diagonalizable, hence semisimple. A pairwise commuting family of such operators therefore has a
basis of joint eigenvectors, and so has every finite-dimensional subspace stable under the
operators and their adjoints, even inside an infinite-dimensional space.

This is the spectral theorem for commuting normal operators, for a definite sesquilinear form
instead of an inner product: neither hermitian symmetry nor positivity of `B` is used. It is the
linear algebra behind the joint eigenvectors of the spherical Hecke operators in a unitary
representation, whose adjoints are the Hecke operators at the conjugate place.

## Main declarations

* `Module.End.apply_eq_star_smul_of_mem_maxGenEigenspace_of_adjoint`: a generalized
  `c`-eigenvector of `T'` is a `star c`-eigenvector of `T`.
* `Module.End.maxGenEigenspace_le_eigenspace_star_of_adjoint`: the same, as an inclusion of
  submodules.
* `Module.End.isSemisimple_of_adjoint`: in finite dimension over an algebraically closed field,
  `T` is semisimple.
* `TauCeti.iSup_iInf_eigenspace_eq_top_of_adjoint`: the joint eigenspaces of a pairwise
  commuting family, each member commuting with an adjoint, span the space.
* `TauCeti.iSup_inf_iInf_eigenspace_of_adjoint_of_invariant`: the same for a finite-dimensional
  subspace stable under the family and the adjoints, with all hypotheses on the subspace only.

Ported from `eigenvector_of_pow_adjoint` and `IsUnitary.le_span_joint_eigenvectors` in
`src/Lib/Weil/Unramified/SplitHecke.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), separated from the Hecke operators.
-/

public section

open Module Module.End

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

namespace Module.End

variable {B : V →ₗ⋆[K] V →ₗ[K] K} {T T' : End K V}

/-- Let `B` be a sesquilinear form with `B y y = 0` only for `y = 0`, and let `T'` be adjoint to
`T` for `B` and commute with it. Then a vector killed by a power of `T' - c` is an eigenvector of
`T` with eigenvalue `star c`. -/
theorem apply_eq_star_smul_of_mem_maxGenEigenspace_of_adjoint (hB : ∀ y, B y y = 0 → y = 0)
    (hadj : ∀ y z, B (T y) z = B y (T' z)) (hcomm : Commute T T') {c : K} {x : V}
    (hx : x ∈ T'.maxGenEigenspace c) : T x = star c • x := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace T' c x).1 hx
  clear hx
  induction k generalizing x with
  | zero => simp_all
  | succ k ih =>
    -- `y = T x - star c • x` is killed by `T' - c`, because `T - star c` kills `T' x - c • x` by
    -- induction and commutes with `T' - c`; moving `T - star c` across `B` gives `B y y = 0`.
    set y : V := T x - star c • x with hy
    have hih : T (T' x - c • x) = star c • (T' x - c • x) := ih (by simpa [pow_succ] using hk)
    have hkill : T' y - c • y = 0 := by
      have hTT' : T (T' x) = T' (T x) := congrArg (· x) hcomm.eq
      simpa [hy, hTT', smul_sub, smul_comm c, sub_sub_sub_comm] using sub_eq_zero.mpr hih
    refine sub_eq_zero.mp (hB y ?_)
    calc B y y = B (T x) y - c * B x y := by simp [hy, starRingEnd_apply]
      _ = B x (T' y - c • y) := by simp [hadj]
      _ = 0 := by simp [hkill]

/-- Let `B` be a sesquilinear form with `B y y = 0` only for `y = 0`, and let `T'` be adjoint to
`T` for `B` and commute with it. Then the generalized `c`-eigenspace of `T'` is contained in the
`star c`-eigenspace of `T`. -/
theorem maxGenEigenspace_le_eigenspace_star_of_adjoint (hB : ∀ y, B y y = 0 → y = 0)
    (hadj : ∀ y z, B (T y) z = B y (T' z)) (hcomm : Commute T T') (c : K) :
    T'.maxGenEigenspace c ≤ T.eigenspace (star c) := fun _ hx ↦
  mem_eigenspace_iff.2 (apply_eq_star_smul_of_mem_maxGenEigenspace_of_adjoint hB hadj hcomm hx)

/-- In finite dimension over an algebraically closed field, let `B` be a sesquilinear form with
`B y y = 0` only for `y = 0`. An endomorphism `T` that commutes with an adjoint `T'` for `B` is
diagonalizable: its eigenspaces span the space. -/
theorem iSup_eigenspace_eq_top_of_adjoint [IsAlgClosed K] [FiniteDimensional K V]
    (hB : ∀ y, B y y = 0 → y = 0) (hadj : ∀ y z, B (T y) z = B y (T' z))
    (hcomm : Commute T T') : ⨆ μ, T.eigenspace μ = ⊤ :=
  eq_top_iff.2 <| (iSup_maxGenEigenspace_eq_top T').ge.trans <| iSup_le fun c ↦
    (maxGenEigenspace_le_eigenspace_star_of_adjoint hB hadj hcomm c).trans
      (le_iSup (fun μ ↦ T.eigenspace μ) (star c))

/-- In finite dimension over an algebraically closed field, let `B` be a sesquilinear form with
`B y y = 0` only for `y = 0`. An endomorphism `T` that commutes with an adjoint `T'` for `B` is
semisimple. -/
theorem isSemisimple_of_adjoint [IsAlgClosed K] [FiniteDimensional K V]
    (hB : ∀ y, B y y = 0 → y = 0) (hadj : ∀ y z, B (T y) z = B y (T' z))
    (hcomm : Commute T T') : T.IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_eq_top_of_adjoint hB hadj hcomm)

end Module.End

namespace TauCeti

variable [IsAlgClosed K] {ι : Type*} {B : V →ₗ⋆[K] V →ₗ[K] K}

/-- In finite dimension over an algebraically closed field, let `B` be a sesquilinear form with
`B y y = 0` only for `y = 0`, and let `T` be a pairwise commuting family of endomorphisms, each
`T i` commuting with an adjoint `T' i` for `B`. Then the joint eigenspaces of the family span the
space. -/
theorem iSup_iInf_eigenspace_eq_top_of_adjoint [FiniteDimensional K V] (T T' : ι → End K V)
    (hB : ∀ y, B y y = 0 → y = 0) (hadj : ∀ i y z, B (T i y) z = B y (T' i z))
    (hcomm : Pairwise fun i j ↦ Commute (T i) (T j)) (hcomm' : ∀ i, Commute (T i) (T' i)) :
    ⨆ χ : ι → K, ⨅ i, (T i).eigenspace (χ i) = ⊤ :=
  iSup_iInf_eigenspace_eq_top_of_isSemisimple T hcomm fun i ↦
    isSemisimple_of_adjoint hB (hadj i) (hcomm' i)

/-- Over an algebraically closed field, let `B` be a sesquilinear form, `T` a family of
endomorphisms and `T' i` an adjoint of `T i` for `B` on a finite-dimensional subspace `p` that
both families preserve. If `B y y = 0` only for `y = 0` in `p`, the `T i` commute pairwise on
`p` and each `T i` commutes with `T' i` on `p`, then `p` is spanned by its joint eigenvectors of
the family: it is the supremum of its intersections with the joint eigenspaces. -/
theorem iSup_inf_iInf_eigenspace_of_adjoint_of_invariant (T T' : ι → End K V)
    (p : Submodule K V) [FiniteDimensional K p] (hp : ∀ i, ∀ x ∈ p, T i x ∈ p)
    (hp' : ∀ i, ∀ x ∈ p, T' i x ∈ p) (hB : ∀ y ∈ p, B y y = 0 → y = 0)
    (hadj : ∀ i, ∀ y ∈ p, ∀ z ∈ p, B (T i y) z = B y (T' i z))
    (hcomm : ∀ i j, ∀ x ∈ p, T i (T j x) = T j (T i x))
    (hcomm' : ∀ i, ∀ x ∈ p, T i (T' i x) = T' i (T i x)) :
    ⨆ χ : ι → K, p ⊓ ⨅ i, (T i).eigenspace (χ i) = p := by
  -- On `p`, with the restriction `B.domRestrict₁₂ p p` of `B`, the restricted operators satisfy
  -- the hypotheses of `isSemisimple_of_adjoint`. The restrictions of `T i`, `T' i` and `B` agree
  -- with them on `p` by definition, so each hypothesis transfers through `Subtype.ext`.
  refine iSup_inf_iInf_eigenspace_of_invariant T p hp
    (fun i j _ ↦ LinearMap.ext fun x ↦ Subtype.ext (hcomm i j x x.property)) fun i ↦
    isSemisimple_of_adjoint (B := B.domRestrict₁₂ p p) (T' := (T' i).restrict (hp' i))
      (fun y hy ↦ Subtype.ext (hB y y.property hy)) (fun y z ↦ hadj i y y.property z z.property)
      (LinearMap.ext fun x ↦ Subtype.ext (hcomm' i x x.property))

end TauCeti
