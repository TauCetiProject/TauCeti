/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.PID
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Range

/-!
# Common eigenvectors from a trace identity

Let `A` be a commuting family of endomorphisms of a finite-dimensional space `V` and `A'` one of a
finite-dimensional space `V'`, over an algebraically closed field. Suppose that a set `Q` of pairs
of operators, stable under left multiplication by the pairs `(A (k a), A' (j a))`, satisfies a trace
identity `tr (t.2 * s) = c * tr t.1` for `t ∈ Q`, with `c ≠ 0`. If `A b` has non-zero trace on the
joint generalised `θ`-eigenspace of the `A (k a)`, then `A'` has a common eigenvector whose system
of eigenvalues `Θ` extends `θ` along `j` and is invariant under the twist by `s`. This transfers
eigensystems along trace identities, as in a comparison of trace formulas for base change.

## Main results

* `Module.End.trace_restrict_ne_zero_of_le_maxGenEigenspace`: an operator has non-zero trace on a
  non-zero part of a generalised eigenspace for a non-zero eigenvalue, in characteristic zero.
* `Module.End.exists_eigenvector_of_trace_mul_eq`: the transfer of eigensystems.
* `Module.End.exists_eigenvector_of_trace_identity`: the same for operators that preserve a
  finite-dimensional subspace and commute on it.

## Provenance

Adapted from the section `EigensystemTransfer` of `src/Lib/General/LinearAlgebra/Eigenvalues.lean`
in https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open LinearMap Submodule

namespace Module.End

variable {K V V' I I' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V']

/-- If `p ≠ ⊥` is finite dimensional, stable under `b` and contained in the generalised eigenspace
of `b` for `c ≠ 0`, then `b` has non-zero trace on `p`, in characteristic zero. -/
theorem trace_restrict_ne_zero_of_le_maxGenEigenspace [CharZero K] {p : Submodule K V}
    [FiniteDimensional K p] {b : End K V} {c : K} (hc : c ≠ 0) (hp_ne : p ≠ ⊥)
    (hp_le : p ≤ maxGenEigenspace b c) (h_stable : ∀ x ∈ p, b x ∈ p) :
    trace K p (restrict b h_stable) ≠ 0 := by
  -- `b - c` is nilpotent on `p`, so it has trace zero: the trace of `b` is `c * finrank K p`.
  have h_nil : IsNilpotent (restrict b h_stable - c • 1) :=
    isNilpotent_iff_of_finite.2 fun v ↦ mem_genEigenspace_top.1
      ((genEigenspace_restrict b p ⊤ c h_stable).ge (hp_le v.property))
  have h_trace : trace K p (restrict b h_stable) = c * finrank K p := by
    simpa [sub_eq_zero] using isNilpotent_trace_of_isNilpotent h_nil
  simp [h_trace, hc, hp_ne]

/-- Generalised eigenspaces for different eigenvalues meet trivially: in a vector space
`V`, a vector killed by a power of `f - μ` that lies in the generalised eigenspace of `f` for
`ν ≠ μ` is zero. -/
private theorem eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace {f : End K V} {μ ν : K}
    (hne : μ ≠ ν) {N : ℕ} {v : V} (hμ : ((f - μ • 1) ^ N) v = 0)
    (hν : v ∈ maxGenEigenspace f ν) : v = 0 :=
  disjoint_def.1 (disjoint_genEigenspace f hne ⊤ ⊤) v ((mem_maxGenEigenspace f μ v).2 ⟨N, hμ⟩) hν

/-- If `s` intertwines `f` and `g`, that is `s * f = g * s`, and `u` commutes with `g`, then
`f * (u * s)` and `g * (u * s)` have the same trace. -/
private theorem trace_mul_mul_eq_of_mul_eq_mul {f g s u : End K V} (hs : s * f = g * s)
    (hu : Commute u g) :
    trace K V (f * (u * s)) = trace K V (g * (u * s)) := by
  rw [trace_mul_comm, mul_assoc, hs, ← mul_assoc, hu.eq, mul_assoc]

/-- Let `G a` be commuting elements of a `K`-algebra `R`, `K` algebraically closed, and let `S` be a
finite-dimensional subspace of `R` that is stable under left multiplication by the `G a`. If `τ` is
a non-zero linear form on `S`, then `τ z ≠ 0` for some joint generalised eigenvector `z ∈ S` of
these multiplications. -/
private theorem exists_pow_sub_smul_mul_eq_zero_of_commute [IsAlgClosed K] {R κ : Type*} [Ring R]
    [Algebra K R] {S : Submodule K R} [FiniteDimensional K S] {G : κ → R}
    (hG_comm : ∀ a a' : κ, Commute (G a) (G a')) (hG_maps : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S)
    {τ : S →ₗ[K] K} (hτ : τ.ker ≠ ⊤) :
    ∃ (χ : κ → K) (z : S), τ z ≠ 0 ∧ ∀ a : κ, ∃ N : ℕ, (G a - χ a • 1) ^ N * (z : R) = 0 := by
  let L (a : κ) : End K R := Algebra.lmul K R (G a)
  -- The restrictions of the `L a` to `S` commute, so `S` is the sum of their joint generalised
  -- eigenspaces, and one of them is not in the kernel of `τ`.
  have h_top := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a ↦ (L a).restrict (hG_maps a))
    (fun a a' _ ↦ LinearMap.ext fun z ↦ Subtype.ext ((hG_comm a a').left_comm z.val))
    fun a ↦ iSup_maxGenEigenspace_eq_top _
  obtain ⟨χ, h_not_le⟩ : ∃ χ : κ → K,
      ¬⨅ a : κ, maxGenEigenspace ((L a).restrict (hG_maps a)) (χ a) ≤ τ.ker := by
    by_contra! h_le
    exact hτ (top_le_iff.1 (h_top ▸ iSup_le h_le))
  obtain ⟨z, hz, hτ_ne⟩ :
      ∃ z ∈ ⨅ a : κ, maxGenEigenspace ((L a).restrict (hG_maps a)) (χ a), τ z ≠ 0 :=
    not_le_iff_exists_mem_notMem.1 h_not_le
  refine ⟨χ, z, hτ_ne, fun a ↦ ?_⟩
  have h_mem : (z : R) ∈ maxGenEigenspace (L a) (χ a) :=
    (genEigenspace_restrict (L a) S ⊤ (χ a) (hG_maps a)).le ((mem_iInf _).1 hz a)
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace (L a) (χ a) z).1 h_mem
  refine ⟨N, ?_⟩
  -- The power of `L a - χ a` is multiplication by the power of `G a - χ a`.
  rwa [show L a = Algebra.lmul K R (G a) from rfl, ← map_one (Algebra.lmul K R), ← map_smul,
    ← map_sub, ← map_pow] at hN

/-- An operator `g` that commutes with every `f a` preserves the joint generalised eigenspace of
the `f a` for any system of eigenvalues `θ`. -/
theorem apply_mem_iInf_maxGenEigenspace_of_commute {f : I → End K V} {g : End K V}
    (hg : ∀ a : I, Commute g (f a)) (θ : I → K) (v : V)
    (hv : v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a) :=
  (mem_iInf _).2 fun a ↦ mapsTo_maxGenEigenspace_of_comm (hg a).symm (θ a) ((mem_iInf _).1 hv a)

section RestrictEigenspace

variable {p : Submodule K V} {f : I → End K V} {g : End K V}
  (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p) (hg_maps : ∀ v ∈ p, g v ∈ p)

/-- Let the operators `f a` and `g` on `V` preserve a subspace `p`. If the restriction of `g` to `p`
commutes with those of the `f a`, then `g` preserves the part in `p` of the joint generalised
eigenspace of the `f a` for any system of eigenvalues `θ`. -/
theorem apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict
    (h_comm : ∀ a : I, Commute (g.restrict hg_maps) ((f a).restrict (hf_maps a))) (θ : I → K)
    (v : V) (hv : v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) := by
  -- The space is the image in `V` of the joint generalised eigenspace of the restrictions.
  rw [inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf_maps] at hv ⊢
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨g.restrict hg_maps u, apply_mem_iInf_maxGenEigenspace_of_commute h_comm θ u hu, rfl⟩

/-- Let the operators `f a` and `g` on `V` preserve a subspace `p`. Suppose that `g` preserves the
part in `p` of the joint generalised `θ`-eigenspace of the `f a` and has non-zero trace on it. Then
the restriction of `g` to `p` has non-zero trace on the joint generalised `θ`-eigenspace of the
restrictions of the `f a`. The hypothesis `h_stable_restrict` serves to state the conclusion; it is
equivalent to `h_stable`. -/
private theorem trace_restrict_iInf_maxGenEigenspace_ne_zero (θ : I → K)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a),
      g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a))
    (h_trace_ne :
      trace K ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) (g.restrict h_stable) ≠ 0)
    (h_stable_restrict : ∀ v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a),
      g.restrict hg_maps v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a)) :
    trace K ↥(⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a))
      ((g.restrict hg_maps).restrict h_stable_restrict) ≠ 0 := by
  -- The eigenspace in `V` is the image of `U`, on which `g` is conjugate to its restriction.
  let U : Submodule K p := ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a)
  have h_image : p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) = U.map p.subtype :=
    inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf_maps
  let e : ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) ≃ₗ[K] U :=
    (LinearEquiv.ofEq _ _ h_image).trans (p.equivSubtypeMap U).symm
  have h_conj : e.conj (g.restrict h_stable) = (g.restrict hg_maps).restrict h_stable_restrict :=
    rfl
  rwa [← h_conj, trace_conj']

end RestrictEigenspace

/-- For families `A` and `A'` of operators on spaces `W` and `W'`, the pairs `(x, y)` such that
`x` commutes with `A`, `y` with `A'`, and `tr (y * t.2 * s) = c * tr (x * t.1)` for all `t` in `Q`
whose second component commutes with `A'`. -/
private def traceIdentityMultipliers {W W' : Type*} {J J' : Sort*} [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] (A : J → End K W) (A' : J' → End K W') (s : End K W') (c : K)
    (Q : Set (End K W × End K W')) : Submodule K (End K W × End K W') where
  carrier := {z : End K W × End K W' |
    (∀ a : J, Commute z.1 (A a)) ∧ (∀ a : J', Commute z.2 (A' a)) ∧
    ∀ t ∈ Q, (∀ a : J', Commute t.2 (A' a)) →
      trace K W' (z.2 * t.2 * s) = c * trace K W (z.1 * t.1)}
  zero_mem' := by simp
  add_mem' := fun ⟨hx, hy, htr⟩ ⟨hx', hy', htr'⟩ ↦
    ⟨fun a ↦ (hx a).add_left (hx' a), fun a ↦ (hy a).add_left (hy' a), fun t ht ht_comm ↦ by
      simp [add_mul, mul_add, htr t ht ht_comm, htr' t ht ht_comm]⟩
  smul_mem' := fun r _ ⟨hx, hy, htr⟩ ↦
    ⟨fun a ↦ (hx a).smul_left r, fun a ↦ (hy a).smul_left r, fun t ht ht_comm ↦ by
      simp [htr t ht ht_comm, mul_left_comm]⟩

section Multipliers

variable {W W' : Type*} {J J' : Sort*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
  {A : J → End K W} {A' : J' → End K W'} {s : End K W'} {c : K} {Q : Set (End K W × End K W')}

/-- The multipliers of a trace identity are stable under left multiplication by a pair
`(A a, A' a')` that maps `Q` into itself, if each of the families `A`, `A'` commutes. -/
private theorem mk_mul_mem_traceIdentityMultipliers (hA : ∀ a b : J, Commute (A a) (A b))
    (hA' : ∀ a b : J', Commute (A' a) (A' b)) {a : J} {a' : J'}
    (hQ : ∀ t ∈ Q, (A a, A' a') * t ∈ Q) {z : End K W × End K W'}
    (hz : z ∈ traceIdentityMultipliers A A' s c Q) :
    (A a, A' a') * z ∈ traceIdentityMultipliers A A' s c Q := by
  obtain ⟨hx, hy, htr⟩ := hz
  refine ⟨fun b ↦ (hA a b).mul_left (hx b), fun b ↦ (hA' a' b).mul_left (hy b),
    fun t ht ht_comm ↦ ?_⟩
  have h_shift : trace K W' (z.2 * (A' a' * t.2) * s) = c * trace K W (z.1 * (A a * t.1)) :=
    htr _ (hQ t ht) fun b ↦ (hA' a' b).mul_left (ht_comm b)
  change trace K W' (A' a' * z.2 * t.2 * s) = c * trace K W (A a * z.1 * t.1)
  rwa [← mul_assoc z.2, ← mul_assoc z.1, (hx a).eq, (hy a').eq] at h_shift

/-- If `s * A' a = A' a' * s` in a commuting family `A'`, the multipliers of a trace identity are
stable under left multiplication by `(0, A' a - A' a')`. -/
private theorem zero_sub_mul_mem_traceIdentityMultipliers (hA' : ∀ a b : J', Commute (A' a) (A' b))
    {a a' : J'} (h_twist : s * A' a = A' a' * s) {z : End K W × End K W'}
    (hz : z ∈ traceIdentityMultipliers A A' s c Q) :
    ((0 : End K W), A' a - A' a') * z ∈ traceIdentityMultipliers A A' s c Q := by
  obtain ⟨-, hy, -⟩ := hz
  refine ⟨by simp, fun b ↦ ((hA' a b).sub_left (hA' a' b)).mul_left (hy b),
    fun t _ ht_comm ↦ ?_⟩
  have h_cycle : trace K W' (A' a * (z.2 * t.2 * s)) = trace K W' (A' a' * (z.2 * t.2 * s)) :=
    trace_mul_mul_eq_of_mul_eq_mul h_twist ((hy a').mul_left (ht_comm a'))
  change trace K W' ((A' a - A' a') * z.2 * t.2 * s) = c * trace K W (0 * z.1 * t.1)
  simpa [sub_mul, mul_assoc, sub_eq_zero] using h_cycle

end Multipliers

/-- Let `G a` be operators on a finite-dimensional space `V'` over an algebraically closed field.
Suppose that the image of a non-zero operator `f`, commuting with a commuting family `A'` indexed by
a type `I'`, lies in the generalised `χ a`-eigenspace of each `G a`. Then `A'` has a common
eigenvector in that image, and the only eigenvalue that `G a` can have at it is `χ a`. -/
private theorem exists_eigenvector_and_forall_eigenvalue_eq [IsAlgClosed K] [FiniteDimensional K V']
    {κ : Sort*} {A' : I' → End K V'} (hA' : ∀ a a' : I', Commute (A' a) (A' a')) {f : End K V'}
    (hf : ∀ a : I', Commute f (A' a)) (hf_ne : f ≠ 0) {G : κ → End K V'} {χ : κ → K}
    (h_range : ∀ (a : κ) (v : V'), f v ∈ maxGenEigenspace (G a) (χ a)) :
    ∃ (Θ : I' → K) (v : V'), f v ≠ 0 ∧ (∀ a : I', A' a (f v) = Θ a • f v) ∧
      ∀ (a : κ) (z : K), G a (f v) = z • f v → χ a = z := by
  obtain ⟨Θ, v, hv, hΘ⟩ :=
    TauCeti.exists_jointEigenvector_mem_range_of_pairwise_commute_of_isAlgClosed
      (fun a b _ ↦ hA' a b) hf hf_ne
  refine ⟨Θ, v, hv, hΘ, fun a z hz ↦ by_contra fun h_ne ↦ ?_⟩
  exact hv (disjoint_def.1 (disjoint_genEigenspace (G a) h_ne ⊤ ⊤) _ (h_range a v)
    (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 hz)))

/-- If `f : End K V` preserves a subspace `U` with non-zero trace on `U`, sends every vector of
`U` into the generalised `χ₀ a`-eigenspace of `G a`, and satisfies
`(G a - χ a • 1) ^ N a ∘ f = 0` for every `a`, then `χ = χ₀`. -/
private theorem eq_of_trace_restrict_ne_zero {κ : Sort*}
    {U : Submodule K V} {f : End K V} (hfU : ∀ v ∈ U, f v ∈ U)
    (htr : trace K U (f.restrict hfU) ≠ 0) {G : κ → End K V} {χ χ₀ : κ → K} {N : κ → ℕ}
    (hN : ∀ (a : κ) (v : V), ((G a - χ a • 1) ^ N a) (f v) = 0)
    (h_eig : ∀ (v : U) (a : κ), f v ∈ maxGenEigenspace (G a) (χ₀ a)) :
    χ = χ₀ := by
  funext a
  by_contra h_ne
  have hzero (v : U) : f v = 0 :=
    eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace h_ne (hN a v) (h_eig v a)
  have hf_zero : f.restrict hfU = 0 := ext fun v ↦ Subtype.ext (hzero v)
  exact htr (by simp [hf_zero])

/-- If `f : End K V` maps all of `V` into a subspace `U` where it has non-zero trace, and
`tr (g * s) = c * tr f` with `c ≠ 0`, then `g ≠ 0`. -/
private theorem ne_zero_of_trace_mul_eq_mul_trace_restrict [FiniteDimensional K V]
    {U : Submodule K V} {f : End K V} (h_range : ∀ v : V, f v ∈ U)
    (htr : trace K U (f.restrict fun v _ ↦ h_range v) ≠ 0)
    {g s : End K V'} {c : K} (hc : c ≠ 0) (h_id : trace K V' (g * s) = c * trace K V f) :
    g ≠ 0 := by
  intro hzero
  have htrace : trace K V f = 0 := by simpa [hzero, hc] using h_id
  exact htr ((trace_restrict_eq_of_forall_mem U f h_range).trans htrace)

/-- If each `π z * f` for `z ∈ S` preserves `U`, then so does `f`, by taking `z = 1`. -/
private theorem preserves_of_mul_preserves_at_one
    {R : Type*} [Ring R] [Algebra K R] {S : Submodule K R}
    {π : R →ₗ[K] End K V} (hπ_one : π 1 = 1) (h_one_mem : (1 : R) ∈ S)
    {U : Submodule K V} {f : End K V} (hSU : ∀ z ∈ S, ∀ v ∈ U, (π z * f) v ∈ U) :
    ∀ v ∈ U, f v ∈ U := by
  intro v hv
  simpa only [hπ_one, one_mul] using hSU 1 h_one_mem v hv

/-- Let `S` be a finite-dimensional subspace of a `K`-algebra `R` over an algebraically closed field
`K`, containing `1` and stable under left multiplication by a commuting family `G : κ → R`. Let
`π : R →ₗ[K] End K V` send `1` to `1`, and let `U ≤ V` be a subspace preserved by `π z * f` for
every `z ∈ S`. If `f` has non-zero trace on `U`, then some joint generalised eigenvector `z ∈ S` of
left multiplication by the `G a` makes `π z * f` have non-zero trace on `U`. -/
private theorem exists_pow_sub_smul_mul_eq_zero_trace_ne_zero [IsAlgClosed K]
    {R κ : Type*} [Ring R] [Algebra K R] {S : Submodule K R} [FiniteDimensional K S]
    {G : κ → R} (hG_comm : ∀ a a' : κ, Commute (G a) (G a'))
    (hGS : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S) (π : R →ₗ[K] End K V) (hπ_one : π 1 = 1)
    (h_one_mem : (1 : R) ∈ S) {U : Submodule K V} {f : End K V}
    (hSU : ∀ z ∈ S, ∀ v ∈ U, (π z * f) v ∈ U)
    (h_trace_ne : trace K U (f.restrict (preserves_of_mul_preserves_at_one hπ_one h_one_mem hSU))
      ≠ 0) :
    ∃ (χ : κ → K) (z : S),
      trace K U ((π z * f).restrict (hSU z z.property)) ≠ 0 ∧
      ∀ a : κ, ∃ N : ℕ, (G a - χ a • 1) ^ N * (z : R) = 0 := by
  -- The linear form `τ z = tr (π z * f | U)` on `S` is non-zero at `1`, by `h_trace_ne`.
  let ρ : S →ₗ[K] End K U :=
    { toFun := fun z ↦ (π z * f).restrict (hSU z z.property)
      map_add' := fun z w ↦ by
        ext v
        change (π (z + w) * f) v.val = (π z * f) v.val + (π w * f) v.val
        simp [map_add, add_mul]
      map_smul' := fun r z ↦ by
        ext v
        change (π (r • z) * f) v.val = r • (π z * f) v.val
        simp [map_smul] }
  let τ : S →ₗ[K] K := trace K U ∘ₗ ρ
  have h_stable := preserves_of_mul_preserves_at_one hπ_one h_one_mem hSU
  have h_one : τ ⟨1, h_one_mem⟩ = trace K U (f.restrict h_stable) := by
    refine congrArg (trace K U) ?_
    ext v
    change (π 1 * f) v.val = f v.val
    rw [hπ_one, one_mul]
  have hτ : τ.ker ≠ ⊤ := fun h_top ↦
    h_trace_ne (h_one.symm.trans (LinearMap.congr_fun (ker_eq_top.1 h_top) ⟨1, h_one_mem⟩))
  exact exists_pow_sub_smul_mul_eq_zero_of_commute hG_comm hGS hτ

/-- Let `A : J → End K V` and `A' : I' → End K V'` be commuting families of operators on
finite-dimensional spaces `V` and `V'` over an algebraically closed field `K`, and let
`s : End K V'`, `k : I → J`, `j : I → I'`, `b : J`, `i : I'`, and `θ : I → K`. Suppose that `A b`
has non-zero trace on the joint generalised `θ`-eigenspace of the `A (k a)` for
`a : I`, and let `Q` be a set of pairs of operators containing `(A b, A' i)` that is stable under
left multiplication by the pairs `(A (k a), A' (j a))` for all `a : I` and
satisfies `tr (t.2 * s) = c * tr t.1` for all `t ∈ Q`, where `c ≠ 0`. Then there is
`y : End K V'` commuting with `A'` such that `y * A' i ≠ 0`, the range of `y` lies in
`maxGenEigenspace (A' (j a)) (θ a)` for every `a : I`, and it lies in
`maxGenEigenspace (A' a - A' a') 0` for all `a a' : I'` with `s * A' a = A' a' * s`. -/
private theorem exists_traceIdentityMultiplier_mul_ne_zero [IsAlgClosed K] [FiniteDimensional K V]
    [FiniteDimensional K V'] {J : Sort*} {A : J → End K V} {A' : I' → End K V'}
    (hA : ∀ a a' : J, Commute (A a) (A a')) (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J)
    (j : I → I') (b : J) (i : I') (θ : I → K)
    (h_trace_ne : trace K ↥(⨅ a : I, maxGenEigenspace (A (k a)) (θ a))
      ((A b).restrict (apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ hA b (k a)) θ)) ≠ 0)
    {s : End K V'} {c : K} (hc : c ≠ 0) {Q : Set (End K V × End K V')} (hQ_mem : (A b, A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace K V' (t.2 * s) = c * trace K V t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, (A (k a), A' (j a)) * t ∈ Q) :
    ∃ y : End K V',
      (∀ a : I', Commute y (A' a)) ∧
      y * A' i ≠ 0 ∧
      (∀ (a : I) (v : V'), y v ∈ maxGenEigenspace (A' (j a)) (θ a)) ∧
      ∀ (a a' : I'), s * A' a = A' a' * s → ∀ v : V', y v ∈ maxGenEigenspace (A' a - A' a') 0 := by
  -- The multipliers `(x, y)` of the trace identity form a space `S` on which commuting pairs `G a`
  -- act. A joint generalised eigenvector `(x, y)` with `tr (x * A b | U) ≠ 0` has `y * A' i ≠ 0`.
  -- `U` is the generalised `θ`-eigenspace of `A ∘ k`.
  let U : Submodule K V := ⨅ a : I, maxGenEigenspace (A (k a)) (θ a)
  have hU {g : End K V} (hg : ∀ a : J, Commute g (A a)) (v : V) (hv : v ∈ U) : (g * A b) v ∈ U :=
    apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ (hg (k a)).mul_left (hA b (k a))) θ v hv
  let S : Submodule K (End K V × End K V') := traceIdentityMultipliers A A' s c Q
  -- The commuting pairs: `(A (k a), A' (j a))`, and `(0, A' a - A' a')` if `s` intertwines the two.
  let κ : Type _ := I ⊕ {e : I' × I' // s * A' e.1 = A' e.2 * s}
  let G : κ → End K V × End K V' :=
    Sum.elim (fun a ↦ (A (k a), A' (j a))) fun ⟨(a, a'), _⟩ ↦ (0, A' a - A' a')
  have hG_comm : ∀ a a' : κ, Commute (G a) (G a') := by simp [κ, G, hA, hA', Prod.commute_iff]
  have hGS : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S := by
    rintro (a | ⟨⟨a, a'⟩, h_twist⟩) z hz
    · exact mk_mul_mem_traceIdentityMultipliers hA hA' (fun t ht ↦ hQ_stable t ht a) hz
    · exact zero_sub_mul_mem_traceIdentityMultipliers hA' h_twist hz
  have one_mem : (1 : End K V × End K V') ∈ S :=
    ⟨fun _ ↦ .one_left _, fun _ ↦ .one_left _, fun t ht _ ↦ by simpa using hQ_trace t ht⟩
  have := apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ hA b (k a)) θ
  -- A generalised eigenvector `(x, y) ∈ S` of multiplication by the `G a` with
  -- `tr (x * A b | U) ≠ 0`.
  obtain ⟨χ, ⟨⟨x, y⟩, hx, hy, htr⟩, hτ_ne, h_nil⟩ :=
    exists_pow_sub_smul_mul_eq_zero_trace_ne_zero hG_comm hGS (LinearMap.fst K (End K V) (End K V'))
      rfl one_mem (fun _ hz ↦ hU hz.left) h_trace_ne
  choose N hN using h_nil
  have hN_fst (a : κ) (v : V) : (((G a).1 - χ a • 1) ^ N a) (x v) = 0 :=
    LinearMap.congr_fun (congrArg Prod.fst (hN a)) v
  have hN_snd (a : κ) (v : V') : (((G a).2 - χ a • 1) ^ N a) (y v) = 0 :=
    LinearMap.congr_fun (congrArg Prod.snd (hN a)) v
  -- The range of `x` is in the generalised `χ a`-eigenspace of `(G a).1`, and `x * A b` is a
  -- non-zero map of `U` to itself: so `χ` is `θ` on the first pairs and `0` on the others.
  have h_eig (v : U) (a : κ) : (x * A b) v ∈ maxGenEigenspace (G a).1 (Sum.elim θ 0 a) := by
    rcases a with a | e
    · exact (mem_iInf _).1 (hU hx v v.property) a
    · exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (by simp [G]))
  obtain rfl : χ = Sum.elim θ 0 :=
    eq_of_trace_restrict_ne_zero (hU hx) hτ_ne (fun a v ↦ hN_fst a (A b v)) h_eig
  -- If `y * A' i = 0`, the identity at `(A b, A' i)` gives `tr (x * A b) = 0`; but `x * A b` has
  -- range in `U`, so this trace is `τ (x, y)`.
  have h_range (v : V) : (x * A b) v ∈ U :=
    (mem_iInf _).2 fun a ↦
      (mem_maxGenEigenspace (A (k a)) (θ a) _).2 ⟨N (.inl a), hN_fst (.inl a) (A b v)⟩
  have h_ne : y * A' i ≠ 0 :=
    ne_zero_of_trace_mul_eq_mul_trace_restrict h_range hτ_ne hc (htr _ hQ_mem (hA' i))
  exact ⟨y, hy, h_ne,
    fun a v ↦ (mem_maxGenEigenspace _ _ _).2 ⟨N (.inl a), hN_snd (.inl a) v⟩,
    fun a a' h_twist v ↦
      (mem_maxGenEigenspace _ _ _).2 ⟨N (.inr ⟨(a, a'), h_twist⟩),
        hN_snd (.inr ⟨(a, a'), h_twist⟩) v⟩⟩

/-- Let `A` and `A'` be commuting families of operators on finite-dimensional spaces `V`
and `V'`, and let `s` be an operator on `V'`. Suppose that `A b` has non-zero trace on the joint
generalised `θ`-eigenspace of the `A (k a)`. Let `Q` be a set of pairs of operators that contains
`(A b, A' i)` and is stable under left multiplication by the `(A (k a), A' (j a))`. Suppose that
`tr (t.2 * s) = c * tr t.1` for all `t` in `Q`, where `c ≠ 0`. Then `A'` has a common eigenvector in
the image of `A' i` whose system of eigenvalues `Θ` satisfies `Θ ∘ j = θ`, and `Θ a = Θ a'` whenever
`s * A' a = A' a' * s`. -/
theorem exists_eigenvector_of_trace_mul_eq [IsAlgClosed K] [FiniteDimensional K V]
    [FiniteDimensional K V'] {J : Sort*} {A : J → End K V} {A' : I' → End K V'}
    (hA : ∀ a a' : J, Commute (A a) (A a')) (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J)
    (j : I → I') (b : J) (i : I') (θ : I → K)
    (h_trace_ne : trace K ↥(⨅ a : I, maxGenEigenspace (A (k a)) (θ a))
      ((A b).restrict (apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ hA b (k a)) θ)) ≠ 0)
    {s : End K V'} {c : K} (hc : c ≠ 0) {Q : Set (End K V × End K V')} (hQ_mem : (A b, A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace K V' (t.2 * s) = c * trace K V t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, (A (k a), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → K) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by
  -- Find a multiplier `y` commuting with `A'` with `y * A' i ≠ 0` whose range lies in the
  -- generalised `θ a`-eigenspace of `A' (j a)` and the `0`-eigenspace of `A' a - A' a'`
  -- (`exists_traceIdentityMultiplier_mul_ne_zero`).
  obtain ⟨y, hy, h_ne, h_range_j, h_range_twist⟩ :=
    exists_traceIdentityMultiplier_mul_ne_zero hA hA' k j b i θ h_trace_ne hc hQ_mem
      hQ_trace hQ_stable
  -- A common eigenvector of the `A' a` in the range of `y * A' i`. It lies in the range of `y`, so
  -- an eigenvalue of `G' a` on it is `Sum.elim θ 0 a`.
  let κ : Type _ := I ⊕ {e : I' × I' // s * A' e.1 = A' e.2 * s}
  let G' : κ → End K V' := Sum.elim (fun a ↦ A' (j a)) fun ⟨(a, a'), _⟩ ↦ A' a - A' a'
  obtain ⟨Θ, v, hv, hΘ, eigval_eq⟩ : ∃ (Θ : I' → K) (v : V'),
      (y * A' i) v ≠ 0 ∧ (∀ a : I', A' a ((y * A' i) v) = Θ a • (y * A' i) v) ∧
      ∀ (a : κ) (z : K), G' a ((y * A' i) v) = z • (y * A' i) v → Sum.elim θ 0 a = z :=
    exists_eigenvector_and_forall_eigenvalue_eq hA' (fun a ↦ (hy a).mul_left (hA' i a)) h_ne
      fun a v ↦ match a with
        | .inl a => h_range_j a (A' i v)
        | .inr ⟨⟨a, a'⟩, h_twist⟩ => h_range_twist a a' h_twist (A' i v)
  have h_invariant (a a' : I') (h_twist : s * A' a = A' a' * s) : Θ a = Θ a' := by
    have h_sub : (A' a - A' a') ((y * A' i) v) = (Θ a - Θ a') • (y * A' i) v := by
      rw [LinearMap.sub_apply, hΘ, hΘ, sub_smul]
    exact sub_eq_zero.1 (eigval_eq (.inr ⟨(a, a'), h_twist⟩) _ h_sub).symm
  have h_extends : Θ ∘ j = θ := funext fun a ↦ (eigval_eq (.inl a) (Θ (j a)) (hΘ (j a))).symm
  exact ⟨Θ, (y * A' i) v, y v, h_invariant, h_extends, LinearMap.congr_fun (hy i).eq v, hv, hΘ⟩

/-- The form of `exists_eigenvector_of_trace_mul_eq` for operators `B a` on a vector
space `V` that preserve a finite-dimensional subspace `p` and commute on it. Let `A'` be a commuting
family on a finite-dimensional space `V'` and `s` an operator on `V'`. Suppose that `B b` has
non-zero trace on the part in `p` of the joint generalised `θ`-eigenspace of the `B (k a)`. Let `Q`
be a set of pairs of operators on `p` and `V'` that contains `(B b | p, A' i)` and is stable under
left multiplication by the `(B (k a) | p, A' (j a))`. Suppose that `tr (t.2 * s) = c * tr t.1` for
all `t` in `Q`, where `c ≠ 0`. Then `A'` has a common eigenvector in the image of `A' i` whose
system of eigenvalues `Θ` satisfies `Θ ∘ j = θ`, and `Θ a = Θ a'` whenever
`s * A' a = A' a' * s`. -/
theorem exists_eigenvector_of_trace_identity [IsAlgClosed K] {p : Submodule K V}
    [FiniteDimensional K p] [FiniteDimensional K V'] {J : Sort*} {B : J → End K V}
    {A' : I' → End K V'} (hB_maps : ∀ a : J, ∀ v ∈ p, B a v ∈ p)
    (hB_comm : ∀ a a' : J, Commute ((B a).restrict (hB_maps a)) ((B a').restrict (hB_maps a')))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → K)
    (h_trace_ne : trace K ↥(p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a))
      ((B b).restrict (apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict
        (fun a ↦ hB_maps (k a)) (hB_maps b) (fun a ↦ hB_comm b (k a)) θ)) ≠ 0)
    {s : End K V'} {c : K} (hc : c ≠ 0) {Q : Set (End K p × End K V')}
    (hQ_mem : ((B b).restrict (hB_maps b), A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace K V' (t.2 * s) = c * trace K p t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, ((B (k a)).restrict (hB_maps (k a)), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → K) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by
  -- Pass to the restrictions `A a` to `p` and their joint generalised `θ`-eigenspace `U`.
  let A (a : J) : End K p := (B a).restrict (hB_maps a)
  let U : Submodule K p := ⨅ a : I, maxGenEigenspace (A (k a)) (θ a)
  have hU_stable : ∀ v ∈ U, A b v ∈ U :=
    apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ hB_comm b (k a)) θ
  have h_stable := apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict
    (fun a ↦ hB_maps (k a)) (hB_maps b) (fun a ↦ hB_comm b (k a)) θ
  exact exists_eigenvector_of_trace_mul_eq (A := A) hB_comm hA' k j b i θ
    (trace_restrict_iInf_maxGenEigenspace_ne_zero (fun a ↦ hB_maps (k a)) (hB_maps b) θ h_stable
      h_trace_ne hU_stable) hc hQ_mem hQ_trace hQ_stable

end Module.End
