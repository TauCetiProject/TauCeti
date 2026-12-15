/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.DirectSum.Internal

/-!
# Homogeneous data for the connecting map of a graded short exact sequence

Let `0 → M --f--> N --π--> P → 0` be a short exact sequence of modules with square-zero
endomorphisms `d`, `e` and `q` intertwined by `f` and `π`, as in
`TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic`, and suppose that `M`, `N` and `P` carry
internal gradings for which `f`, `π` and `e` are homogeneous of degrees `a`, `b` and `c`. The
connecting map `δ : H(q) → H(d)` (`LinearMap.homologyδ`) sends the class of a cycle `π n` with
`e n = f m` to the class of `m`. A cycle `z` of `P` of degree `p` is `π n` for some `n` of degree
`p - b`, since the component of degree `p - b` of any lift is again a lift; then `e n = f m` has
degree `p - b + c`, and since `f` is injective and homogeneous, the component of degree
`p - b + c - a` of `m` is again a preimage, and a cycle
(`TauCeti.InternalGrading.exists_homogeneous_connecting_lift`). So `δ` is homogeneous of degree
`c - a - b`.

For complexes with differentials of degree `-1` and maps `f`, `π` of degree `0` this is the usual
statement that the connecting map lowers degrees by one. Allowing `f` and `π` to have nonzero
degrees covers the Bockstein sequence of multiplication by a homogeneous element of nonzero degree,
in which the connecting map moves degrees by minus one minus the degree of that element. The lift is
stated on elements, so that it also applies to connecting maps characterized only by their values
on classes, such as those of `TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`.

## Main results

* `TauCeti.InternalGrading.exists_homogeneous_connecting_lift`: a cycle of `P` of degree `p` is
  `π n` with `n` of degree `p - b` and `e n = f m` for a cycle `m` of degree `p + k`, where
  `a + k + b = c`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, Theorem 1.3.1 (the long exact homology sequence).
-/

public section

open DirectSum

namespace TauCeti.InternalGrading

variable {ι : Type*} [DecidableEq ι] [AddCommGroup ι] {R S T M N P : Type*}
  [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [Module R M] [Module S M] [AddCommMonoid N] [Module R N] [Module S N]
  [AddCommMonoid P] [Module R P] [Module T P] {σ : S →+* T}
  {d : M →ₗ[S] M} {e : N →ₗ[S] N} {q : P →ₗ[T] P} {f : M →ₗ[S] N} {π : N →ₛₗ[σ] P}
  (GM : InternalGrading R M ι) (GN : InternalGrading R N ι) (GP : InternalGrading R P ι)
  {a b c k : ι} (hfG : LinearMap.IsHomogeneous f GM.piece GN.piece a)
  (hπG : ∀ ⦃p : ι⦄ ⦃x : N⦄, x ∈ GN.piece p → π x ∈ GP.piece (p + b))
  (heG : LinearMap.IsHomogeneous e GN.piece GN.piece c) (hk : a + k + b = c)

include hfG hπG heG hk in
/-- **Homogeneous data for the connecting map.** For a short exact sequence
`0 → M --f--> N --π--> P → 0` of graded differential modules in which `f`, `π` and `e` are
homogeneous of degrees `a`, `b` and `c`, a cycle `z` of `P` of degree `p` is `π n` for some `n` of
degree `p - b` with `e n = f m` for a cycle `m` of `M` of degree `p + k`, where `a + k + b = c`. The
connecting map sends the class of `z` to the class of `m`. -/
theorem exists_homogeneous_connecting_lift (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hinj : Function.Injective f) (hπ : Function.Surjective π) (hexact : Function.Exact f π)
    (hπe : π ∘ₛₗ e = q ∘ₛₗ π) {p : ι} {z : P} (hz : z ∈ GP.piece p) (hqz : q z = 0) :
    ∃ n ∈ GN.piece (p - b), ∃ m ∈ GM.piece (p + k), π n = z ∧ e n = f m ∧ d m = 0 := by
  -- The component of degree `p - b` of a lift of `z` is again a lift of `z`.
  obtain ⟨n₁, hn₁, hπn₁⟩ : ∃ n₁ ∈ GN.piece (p - b), π n₁ = z := by
    obtain ⟨n, hn⟩ := hπ z
    refine ⟨decompose GN.piece n (p - b), SetLike.coe_mem _, ?_⟩
    have h := DirectSum.map_decompose_shift GN.piece GP.piece π.toAddMonoidHom (· + b)
      (add_left_injective b) (fun _ _ hx ↦ hπG hx) (p - b) n
    have hz' : z ∈ GP.piece (p - b + b) := by rwa [sub_add_cancel]
    simpa only [LinearMap.toAddMonoidHom_coe, hn, decompose_of_mem_same GP.piece hz'] using h
  have hen₁ : e n₁ ∈ GN.piece (p + k + a) := by
    have h := heG.map_mem hn₁
    rwa [← hk, show p - b + (a + k + b) = p + k + a by abel] at h
  obtain ⟨m, hm⟩ := (hexact (e n₁)).mp <| by
    rw [← LinearMap.comp_apply, hπe, LinearMap.comp_apply, hπn₁, hqz]
  -- The component of degree `p + k` of a preimage of `e n₁` is again a preimage, and a cycle.
  have hfm : f (decompose GM.piece m (p + k)) = e n₁ := by
    rw [hfG.map_decompose, hm, decompose_of_mem_same GN.piece hen₁]
  refine ⟨n₁, hn₁, decompose GM.piece m (p + k), SetLike.coe_mem _, hπn₁, hfm.symm, hinj ?_⟩
  have hfd := LinearMap.ext_iff.mp hf (decompose GM.piece m (p + k))
  have hee := LinearMap.ext_iff.mp he n₁
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hfd hee
  rw [hfd, hfm, hee, map_zero]

end TauCeti.InternalGrading
