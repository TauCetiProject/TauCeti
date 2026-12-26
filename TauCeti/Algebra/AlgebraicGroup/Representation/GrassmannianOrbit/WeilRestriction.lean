/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.Closure
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeilRestriction

/-!
# Orbit closures for Weil restrictions of representations

Let `B` be a commutative algebra over a commutative ring `R` that is finitely generated and
projective as an `R`-module, let `G = Spec H` be an affine group scheme over `B`, and let `M` be a
representation of `G`. The Weil restriction `Res_{B/R} G` acts on the `R`-module `M`
(`TauCeti.Algebra.WeilRestriction.comodule`), and its points act `B`-linearly. This file gives the
consequences for the orbit closures of `Res_{B/R} G` in the Grassmannians of quotients of the
`R`-module `M`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.schemeStableLocus_lsmul_le_ker_grassmannianOrbitClosureι`: the
  orbit closure of a submodule stable under `b : B` consists of submodules stable under `b`.
* `TauCeti.Algebra.WeilRestriction.isIso_grassmannianOrbitClosureToSpec_of_mem_iff`: the orbit
  closure of `c M`, for `c : B`, is the base.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i and Chapter 7.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module.Grassmannian
open TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {R B M : Type u} (H : Type u) [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Projective R B] [CommRing H] [HopfAlgebra B H] [AddCommGroup M] [Module R M] [Module B M]
  [IsScalarTower R B M] [Comodule B H M] {k : ℕ}

/-- If `W` is stable under multiplication by `b : B`, then the orbit closure of `W` under the Weil
restriction of a group acting on the `B`-module `M` is contained in the closed subscheme of
submodules stable under `b`. -/
theorem schemeStableLocus_lsmul_le_ker_grassmannianOrbitClosureι (W : G(k, M; R)) (b : B)
    (hW : ∀ m ∈ W.toSubmodule, b • m ∈ W.toSubmodule) :
    letI := comodule R B H M
    schemeStableLocus k (Algebra.lsmul R R M b) ≤
      (Comodule.grassmannianOrbitClosureι (WeilRestriction R B H) W).ker := by
  let := comodule R B H M
  have h := Comodule.schemeStableLocus_le_ker_grassmannianOrbitMap W (lsmulHom R H M b)
  rw [lsmulHom_toLinearMap, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at h
  rw [Comodule.ker_grassmannianOrbitClosureι]
  exact h hW

/-- The orbit closure of a submodule of the form `c M` with `c : B` under the Weil restriction of a
group acting on the `B`-module `M` is the base `Spec R`, since the points of the Weil restriction
act `B`-linearly. -/
theorem isIso_grassmannianOrbitClosureToSpec_of_mem_iff (W : G(k, M; R)) (c : B)
    (hW : ∀ m, m ∈ W.toSubmodule ↔ ∃ m', c • m' = m) :
    letI := comodule R B H M
    IsIso (Comodule.grassmannianOrbitClosureToSpec (WeilRestriction R B H) W) := by
  let := comodule R B H M
  refine Comodule.isIso_grassmannianOrbitClosureToSpec W fun m hm ↦ ?_
  obtain ⟨m, rfl⟩ := (hW m).1 hm
  have h := LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint (lsmulHom R H M c)
    (AlgHom.id R (WeilRestriction R B H))) (1 ⊗ₜ m)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    lsmulHom_toLinearMap, Algebra.lsmul_coe] at h
  refine Set.mem_of_eq_of_mem h.symm ?_
  generalize Comodule.endOfPoint M (AlgHom.id R (WeilRestriction R B H)) (1 ⊗ₜ m) = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, Algebra.lsmul_coe]
    exact Submodule.tmul_mem_baseChange_of_mem a ((hW _).2 ⟨x, rfl⟩)

end TauCeti.Algebra.WeilRestriction
