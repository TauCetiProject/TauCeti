/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.TensorProduct
import TauCeti.Algebra.Algebra.Hom

/-!
# Maps of modules compatible with the bar involution

Let `ψ` be Lusztig's bar involution of `U = QuantizedEnvelopingAlgebra D q`, semilinear for an
involution `σ` of the field with `σ q = q⁻¹`. A `σ`-semilinear map `g : M → N` of `U`-modules is
compatible with `ψ` if `g (u m) = ψ(u) g m` for all `u ∈ U`. This file shows that it is enough to
check this on the generators, and that a tensor product of two such maps is compatible with the
action of `U ⊗ U` and the map `ψ ⊗ ψ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.map_smul_eq_lusztigBar_smul`: the criterion on generators.
* `TauCeti.QuantizedEnvelopingAlgebra.map_tensorPairAction_eq_tensorBar`:
  `(g ⊗ g') (t x) = (ψ ⊗ ψ)(t) (g ⊗ g') x` for `t ∈ U ⊗ U` and `x ∈ M ⊗ M'`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.12 and §27.1.2.
-/

public section

open TensorProduct TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {σ : K →+* K} (hq : q ≠ 0) (hσ : σ q = q⁻¹)
  (hσ₂ : Function.Involutive σ)
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

local notation "U" => QuantizedEnvelopingAlgebra D q

/-- **Criterion.** A `σ`-semilinear map of `U`-modules that commutes with the `Eᵢ` and `Fᵢ` and
sends `K_y m` to `K_(-y) g m` satisfies `g (u m) = ψ(u) g m` for all `u ∈ U`, where `ψ` is Lusztig's
bar involution. -/
theorem map_smul_eq_lusztigBar_smul {g : M →ₛₗ[σ] N}
    (he : ∀ i m, g (e D q i • m) = e D q i • g m) (hf : ∀ i m, g (f D q i • m) = f D q i • g m)
    (hk : ∀ y m, g (k D q y • m) = k D q (-y) • g m) (u : U) (m : M) :
    g (u • m) = lusztigBar D hq hσ hσ₂ u • g m := by
  induction u using QuantizedEnvelopingAlgebra.induction generalizing m with
  | algebraMap' c => rw [lusztigBar_algebraMap, algebraMap_smul, algebraMap_smul, map_smulₛₗ]
  | e i => rw [lusztigBar_e, he]
  | f i => rw [lusztigBar_f, hf]
  | k y => rw [lusztigBar_k, hk]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]

variable {M' : Type*} [AddCommGroup M'] [Module K M'] [Module (QuantizedEnvelopingAlgebra D q) M']
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M']
  {N' : Type*} [AddCommGroup N'] [Module K N'] [Module (QuantizedEnvelopingAlgebra D q) N']
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N']

/-- If `g (u m) = ψ(u) g m` and `g' (u m') = ψ(u) g' m'` for Lusztig's bar involution `ψ`, then
`(g ⊗ g') (t x) = (ψ ⊗ ψ)(t) (g ⊗ g') x` for `t ∈ U ⊗ U` and `x ∈ M ⊗ M'`. -/
theorem map_tensorPairAction_eq_tensorBar {g : M →ₛₗ[σ] N} {g' : M' →ₛₗ[σ] N'}
    (hg : ∀ (u : U) m, g (u • m) = lusztigBar D hq hσ hσ₂ u • g m)
    (hg' : ∀ (u : U) m, g' (u • m) = lusztigBar D hq hσ hσ₂ u • g' m)
    (t : U ⊗[K] U) (x : M ⊗[K] M') :
    TensorProduct.map g g' (tensorPairAction K M M' t x) =
      tensorPairAction K N N' (tensorBar D hq hσ hσ₂ t) (TensorProduct.map g g' x) := by
  let ψ : U →ₛₗ[σ] U := (lusztigBar D hq hσ hσ₂).toRingHom.toSemilinearMapOfAlgebra
    (lusztigBar_algebraMap D hq hσ hσ₂)
  have hψ (u : U) : ψ u = lusztigBar D hq hσ hσ₂ u := by simp [ψ]
  have h : tensorBar D hq hσ hσ₂ = TensorProduct.map ψ ψ := TensorProduct.ext' fun a b => by
    rw [tensorBar_tmul, TensorProduct.map_tmul, hψ, hψ]
  rw [h]
  exact map_tensorPairAction K (fun u m => by rw [hg, hψ]) (fun u m => by rw [hg', hψ]) t x

end TauCeti.QuantizedEnvelopingAlgebra
