/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# Differentiating the linear-Hom comodule

For a finite-projective right comodule `M` and a right comodule `N` over a commutative Hopf algebra
`H`, differentiating the `Comodule.linearHom` representation on `Hom_R(M, N) ≃ M* ⊗ N` gives the
commutator `(d • f) m = d • (f m) - f (d • m)`.

## Main declarations

* `TauCeti.Comodule.differential_linearHom_apply`: the differentiated linear-Hom action computes
  the commutator with a tangent vector.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

/-- **The differentiated linear-Hom representation.** Differentiating `Comodule.linearHom` gives
the commutator `(d • f) m = d • (f m) - f (d • m)`. -/
theorem differential_linearHom_apply {R H M N : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [AddCommGroup M] [Module R M] [Comodule R H M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N] [Comodule R H N]
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (f : M →ₗ[R] N) (m : M) :
    (letI := Comodule.linearHom (R := R) (H := H) (M := M) (N := N)
     Comodule.differential (R := R) (H := H) d f) m =
      Comodule.differential (R := R) (H := H) d (f m) -
        f (Comodule.differential (R := R) (H := H) d m) := by
  let _ := Comodule.dual R H M
  let _ := Comodule.tensor (R := R) (C := H) (M := Module.Dual R M) (N := N)
  let _ := Comodule.linearHom (R := R) (H := H) (M := M) (N := N)
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv R M N).surjective f
  have hd (u : Module.Dual R M ⊗[R] N) :
      (letI := Comodule.linearHom (R := R) (H := H) (M := M) (N := N)
       Comodule.differential (R := R) (H := H) d ((dualTensorHomEquiv R M N) u)) =
        (dualTensorHomEquiv R M N)
          (Comodule.differential (R := R) (H := H) (M := Module.Dual R M ⊗[R] N) d u) := by
    simp only [Comodule.differential_apply, Comodule.linearHom_coact,
      LinearEquiv.symm_apply_apply, LinearMap.tensorComponent_map,
      LinearMap.comp_id, ← toLinearMap_dualTensorHomEquiv]
    rfl
  rw [hd t]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [hx, hy]
    abel
  | tmul φ n =>
    rw [Comodule.differential_tensor_tmul, map_add]
    simp only [LinearMap.add_apply, dualTensorHomEquiv_tmul, Comodule.differential_dual_apply,
      neg_smul, map_smul]
    abel

end TauCeti.Comodule
