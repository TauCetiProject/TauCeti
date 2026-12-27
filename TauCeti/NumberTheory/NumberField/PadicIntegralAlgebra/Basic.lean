/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Algebra.Pi
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The integral `p`-adic algebra of a number field

For a number field `K` and a prime `p`, the **integral `p`-adic algebra** of `K` is

```text
O_p = ℤ_p ⊗[ℤ] 𝓞 K,
```

with the scalars `ℤ_p` on the left, as a topological ring for the module topology over `ℤ_p`
(`TauCeti.NumberField.PadicIntegralAlgebra K p`). It is the ring on whose unit group the
`p`-adic weight characters of Hilbert modular forms live: a weight is a continuous character
of `O_pˣ`, and the norm `O_pˣ → ℤ_pˣ` produces the central weight factor.

No hypothesis on the splitting or ramification of `p` in `K` is made. The algebra is free of rank
`[K : ℚ]` over `ℤ_p` (`TauCeti.NumberField.PadicIntegralAlgebra.finrank_eq`), even when `p` ramifies
in `K`, where `O_p` is not a product of copies of `ℤ_p`. Its topology is the coordinate topology
of any `ℤ_p`-basis; it is compact and Hausdorff, multiplication and every `ℤ_p`-linear map are
continuous (`IsModuleTopology.continuous_of_linearMap`), and the powers of `p` tend to `0`.

The norm of `O_p` is `Algebra.norm ℤ_p`, the determinant of multiplication, and the norm on units
is `TauCeti.Algebra.normUnits ℤ_p`. On the image of the ring of integers the norm is the global
norm: `N(1 ⊗ x) = N_{K/ℚ}(x)`, also on global units
(`TauCeti.NumberField.PadicIntegralAlgebra.normUnits_unitsMap_algebraMap`). The inclusion
`𝓞 K → O_p`, `x ↦ 1 ⊗ x`, is injective, so a global unit other than `1` stays different from `1`
in `O_p`, even when its norm is `1`.

A `ℤ_p`-algebra map `O_p → E` is the same as a ring map `σ : 𝓞 K → E`
(`TauCeti.NumberField.PadicIntegralAlgebra.liftEquiv`). After scalar extension to a field `E` of
characteristic zero in which `K` splits, the norm is the product over the `[K : ℚ]` embeddings
`σ : K → E` of the maps `a ⊗ y ↦ a σ(y)`
(`TauCeti.NumberField.PadicIntegralAlgebra.algebraMap_norm_eq_prod_embeddings`). This is a
statement about the generic fibre: integrally, at a ramified prime, `O_p` does not split.

For `r : ℕ` the **principal unit group** `H_r ≤ O_pˣ` consists of the units `u` with
`u ≡ 1 (mod p ^ r O_p)`; it is the kernel of reduction of units modulo `p ^ r`. The groups `H_r`
decrease with `r`, start at `H_0 = O_pˣ`, are open of finite index, and meet in the identity.
Being compact, they form a basis of neighbourhoods of `1`; in particular `u ^ p ^ n → 1` for every
`u ∈ H_1`. So `O_pˣ` is a nonarchimedean group, and each `H_r` is a compact, totally disconnected
group.

## Main definitions

* `TauCeti.NumberField.PadicIntegralAlgebra K p`: the integral `p`-adic algebra `ℤ_p ⊗[ℤ] 𝓞 K`,
  with its module topology over `ℤ_p`.
* `TauCeti.NumberField.PadicIntegralAlgebra.tensorProductEquiv`: its identification with the
  tensor product `ℤ_p ⊗[ℤ] 𝓞 K`.
* `TauCeti.NumberField.PadicIntegralAlgebra.liftEquiv`: `ℤ_p`-algebra maps out of `O_p` are ring
  maps out of `𝓞 K`.
* `TauCeti.NumberField.PadicIntegralAlgebra.liftUnitsHom`: the continuous homomorphism
  `O_pˣ →ₜ* Eˣ` on units induced by a ring map `𝓞 K →+* E`.
* `TauCeti.NumberField.PadicIntegralAlgebra.principalUnits K p r`: the principal unit group `H_r`.
* `TauCeti.NumberField.PadicIntegralAlgebra.normUnitsContinuous`: the continuous norm on units
  `O_pˣ →ₜ* ℤ_pˣ`.
* `TauCeti.NumberField.PadicIntegralAlgebra.ratAlgEquiv`,
  `TauCeti.NumberField.PadicIntegralAlgebra.ratUnitsEquiv`, the algebra and unit group
  identifications for `K = ℚ`.

## Main results

* `TauCeti.NumberField.PadicIntegralAlgebra.normUnitsContinuous_mem_unitsPrincipal`:
  `N_p` maps the principal unit group `H_r` into `1 + pʳ ℤ_p`.
* `TauCeti.NumberField.PadicIntegralAlgebra.finrank_eq`: `O_p` has rank `[K : ℚ]` over `ℤ_p`, so
  the norm of a scalar `a` is `a ^ [K : ℚ]`.
* `TauCeti.NumberField.PadicIntegralAlgebra.tendsto_prime_pow_atTop_nhds_zero`: `pⁿ → 0` in
  `O_p`.
* `TauCeti.NumberField.PadicIntegralAlgebra.span_le_jacobson`: `p` lies in the Jacobson radical
  of `O_p`.
* `TauCeti.NumberField.PadicIntegralAlgebra.isLeftRegular_natCast`: for `K` of characteristic
  zero, a nonzero natural number is a nonzerodivisor of `O_p`.
* `TauCeti.NumberField.PadicIntegralAlgebra.natCard_quotient_span_pow`: `O_p ⧸ pᵏ O_p` has
  `p ^ ([K : ℚ] k)` elements.
* `TauCeti.NumberField.PadicIntegralAlgebra.norm_algebraMap_ringOfIntegers`,
  `TauCeti.NumberField.PadicIntegralAlgebra.normUnits_unitsMap_algebraMap`: the norm of `1 ⊗ x`
  is the global norm of `x`, for integers and for units.
* `TauCeti.NumberField.PadicIntegralAlgebra.algebraMap_norm_eq_prod_embeddings`: over a splitting
  field of characteristic zero, the norm is the product over all embeddings of `K`.
* `TauCeti.NumberField.PadicIntegralAlgebra.mem_principalUnits_iff`: `u ∈ H_r ↔ pʳ ∣ u - 1`.
* `TauCeti.NumberField.PadicIntegralAlgebra.pow_mem_principalUnits_succ`: for `s ≥ 1`, the
  `p`-th power map sends `H_s` into `H_(s+1)`.
* `TauCeti.NumberField.PadicIntegralAlgebra.isOpen_principalUnits` and the `FiniteIndex`
  instance: each `H_r` is an open subgroup of finite index.
* `TauCeti.NumberField.PadicIntegralAlgebra.continuous_restrict_principalUnits`:
  continuity of the restriction to `H_s` after coercing values from `Rˣ` to `R`.
* `TauCeti.NumberField.PadicIntegralAlgebra.iInf_principalUnits`: the `H_r` meet in `1`.
* `TauCeti.NumberField.PadicIntegralAlgebra.hasBasis_nhds_one_principalUnits`: the `H_r` form a
  basis of neighbourhoods of `1` in `O_pˣ`; the instances record that `O_pˣ` is a nonarchimedean
  group and that each `H_r` is compact.
* `TauCeti.NumberField.PadicIntegralAlgebra.tendsto_pow_prime_pow_of_mem_principalUnits`:
  `u ^ p ^ n → 1` for `u ∈ H_1`.

## References

* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1.
* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2.
-/

public section

open Filter
open scoped TensorProduct NumberField Topology

namespace TauCeti.NumberField

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]

/-- The **integral `p`-adic algebra** `O_p = ℤ_p ⊗[ℤ] 𝓞 K` of a number field `K` at a prime `p`,
with the scalars `ℤ_p` on the left. It carries the module topology over `ℤ_p`. The definition
makes sense for any field `K`; its finiteness and topological properties use that `K` is a number
field. -/
def PadicIntegralAlgebra : Type _ :=
  ℤ_[p] ⊗[ℤ] 𝓞 K

namespace PadicIntegralAlgebra

noncomputable instance : CommRing (PadicIntegralAlgebra K p) :=
  inferInstanceAs (CommRing (ℤ_[p] ⊗[ℤ] 𝓞 K))

noncomputable instance : Algebra ℤ_[p] (PadicIntegralAlgebra K p) :=
  inferInstanceAs (Algebra ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 K))

/-- The ring of integers acts on `O_p` through the right tensor factor, `x ↦ 1 ⊗ x`. -/
noncomputable instance : Algebra (𝓞 K) (PadicIntegralAlgebra K p) :=
  letI : Algebra (𝓞 K) (ℤ_[p] ⊗[ℤ] 𝓞 K) := Algebra.TensorProduct.rightAlgebra
  inferInstanceAs (Algebra (𝓞 K) (ℤ_[p] ⊗[ℤ] 𝓞 K))

/-- `O_p` carries the module topology over `ℤ_p`; for a number field this is the coordinate
topology of any `ℤ_p`-basis. -/
noncomputable instance : TopologicalSpace (PadicIntegralAlgebra K p) :=
  moduleTopology ℤ_[p] _

instance : IsModuleTopology ℤ_[p] (PadicIntegralAlgebra K p) :=
  ⟨rfl⟩

/-- The integral `p`-adic algebra is the tensor product `ℤ_p ⊗[ℤ] 𝓞 K`. -/
noncomputable def tensorProductEquiv : ℤ_[p] ⊗[ℤ] 𝓞 K ≃ₐ[ℤ_[p]] PadicIntegralAlgebra K p :=
  AlgEquiv.refl

/-- The inclusion of the ring of integers is `x ↦ 1 ⊗ x`. -/
theorem tensorProductEquiv_one_tmul (x : 𝓞 K) :
    tensorProductEquiv K p (1 ⊗ₜ x) = algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x :=
  -- The algebra structure over `𝓞 K` is `Algebra.TensorProduct.rightAlgebra`, whose algebra map
  -- is the right tensor inclusion `x ↦ 1 ⊗ x`.
  (rfl)

/-- The inclusion of the scalars is `a ↦ a ⊗ 1`. -/
theorem tensorProductEquiv_tmul_one (a : ℤ_[p]) :
    tensorProductEquiv K p (a ⊗ₜ 1) = algebraMap ℤ_[p] (PadicIntegralAlgebra K p) a := by
  simpa using (tensorProductEquiv K p).commutes a

/-- The pure tensor `a ⊗ x` is the product of the scalar `a` and the integer `x`. -/
@[simp]
theorem tensorProductEquiv_tmul (a : ℤ_[p]) (x : 𝓞 K) :
    tensorProductEquiv K p (a ⊗ₜ x) =
      algebraMap ℤ_[p] (PadicIntegralAlgebra K p) a * algebraMap (𝓞 K) _ x := by
  rw [← tensorProductEquiv_tmul_one, ← tensorProductEquiv_one_tmul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

section Lift

variable (E : Type*) [CommRing E] [Algebra ℤ_[p] E]

/-- **The universal property of `O_p`.** A `ℤ_p`-algebra map `O_p → E` is the same as a ring map
`σ : 𝓞 K → E`; the map attached to `σ` sends `a ⊗ x` to `a σ(x)`. -/
noncomputable def liftEquiv : (𝓞 K →+* E) ≃ (PadicIntegralAlgebra K p →ₐ[ℤ_[p]] E) :=
  (RingHom.equivIntAlgHom (𝓞 K) E).trans <|
    (Algebra.TensorProduct.liftEquivRight ℤ ℤ_[p] (𝓞 K) E).trans <|
      AlgEquiv.arrowCongr (tensorProductEquiv K p) AlgEquiv.refl

variable {K p E}

@[simp]
theorem liftEquiv_apply_algebraMap (σ : 𝓞 K →+* E) (x : 𝓞 K) :
    liftEquiv K p E σ (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x) = σ x := by
  simp [liftEquiv, -tensorProductEquiv_tmul, ← tensorProductEquiv_one_tmul]

theorem liftEquiv_apply_tensorProductEquiv_tmul (σ : 𝓞 K →+* E) (a : ℤ_[p]) (x : 𝓞 K) :
    liftEquiv K p E σ (tensorProductEquiv K p (a ⊗ₜ x)) = algebraMap ℤ_[p] E a * σ x := by
  simp

@[simp]
theorem liftEquiv_symm_apply (f : PadicIntegralAlgebra K p →ₐ[ℤ_[p]] E) (x : 𝓞 K) :
    (liftEquiv K p E).symm f x = f (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x) := by
  conv_rhs => rw [← (liftEquiv K p E).apply_symm_apply f]
  rw [liftEquiv_apply_algebraMap]

/-- Two `ℤ_p`-algebra maps out of `O_p` agree once they agree on the image of `𝓞 K`. -/
@[ext]
theorem algHom_ext {f g : PadicIntegralAlgebra K p →ₐ[ℤ_[p]] E}
    (h : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = g (algebraMap (𝓞 K) _ x)) : f = g :=
  (liftEquiv K p E).symm.injective <| RingHom.ext fun x ↦ by simpa using h x

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℤ_[p] E]

/-- Every `ℤ_p`-algebra homomorphism `O_p →ₐ[ℤ_p] E` induced by `σ : 𝓞 K →+* E` is continuous for
the module topology on `O_p`. -/
@[continuity, fun_prop]
theorem continuous_liftEquiv (σ : 𝓞 K →+* E) : Continuous (liftEquiv K p E σ) :=
  IsModuleTopology.continuous_of_linearMap (liftEquiv K p E σ).toLinearMap

/-- The continuous homomorphism `O_pˣ →ₜ* Eˣ` on units induced by a ring homomorphism
`σ : 𝓞 K →+* E` via `liftEquiv`. -/
noncomputable def liftUnitsHom (σ : 𝓞 K →+* E) : (PadicIntegralAlgebra K p)ˣ →ₜ* Eˣ :=
  ContinuousMonoidHom.unitsMap
    ⟨(liftEquiv K p E σ : PadicIntegralAlgebra K p →* E), continuous_liftEquiv σ⟩

@[simp]
theorem coe_liftUnitsHom_apply (σ : 𝓞 K →+* E) (x : (PadicIntegralAlgebra K p)ˣ) :
    (liftUnitsHom (K := K) (p := p) σ x : E) = liftEquiv K p E σ x := by
  simp [liftUnitsHom]

end Lift

/-- The powers of `p` tend to `0` in `O_p`. -/
theorem tendsto_prime_pow_atTop_nhds_zero :
    Filter.Tendsto (fun n : ℕ ↦ (p : PadicIntegralAlgebra K p) ^ n) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (p : ℤ_[p]) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one PadicInt.norm_p_lt_one
  simpa [Function.comp_def] using
    ((continuous_algebraMap ℤ_[p] (PadicIntegralAlgebra K p)).tendsto 0).comp h

variable {K p} in
/-- If `K` has characteristic zero, a nonzero natural number is a nonzerodivisor of `O_p`: the
ring of integers is torsion-free, hence flat, over `ℤ`, so `O_p` is flat over the domain `ℤ_p`. -/
theorem isLeftRegular_natCast [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    IsLeftRegular (n : PadicIntegralAlgebra K p) := by
  have : Module.Flat ℤ_[p] (PadicIntegralAlgebra K p) :=
    Module.Flat.of_linearEquiv (tensorProductEquiv K p).symm.toLinearEquiv
  have h := Module.Flat.isSMulRegular_of_isRegular (M := PadicIntegralAlgebra K p)
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hn : (n : ℤ_[p]) ≠ 0))
  simpa only [map_natCast] using
    ((isSMulRegular_algebraMap_iff (PadicIntegralAlgebra K p)).mpr h).isLeftRegular

/-- `O_p` is integral over `ℤ_p`: it is the base change of `𝓞 K`, which is integral over `ℤ`. -/
instance : Algebra.IsIntegral ℤ_[p] (PadicIntegralAlgebra K p) :=
  inferInstanceAs (Algebra.IsIntegral ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 K))

/-- **`p` lies in the Jacobson radical of `O_p`.** The algebra `O_p` is integral over the local
ring `ℤ_p`, whose maximal ideal is generated by `p`. Consequently `1 + p a` is a unit of `O_p` for
every `a`. -/
theorem span_le_jacobson :
    Ideal.span {(p : PadicIntegralAlgebra K p)} ≤ Ring.jacobson (PadicIntegralAlgebra K p) := by
  have h := Ideal.map_le_ringJacobson_of_isIntegral (B := PadicIntegralAlgebra K p)
    (I := Ideal.span {(p : ℤ_[p])})
    ((Ideal.span_singleton_le_iff_mem _).mpr PadicInt.p_mem_jacobson)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

section NumberField

variable [NumberField K]

instance : Module.Free ℤ_[p] (PadicIntegralAlgebra K p) :=
  .of_equiv (tensorProductEquiv K p).toLinearEquiv

instance : Module.Finite ℤ_[p] (PadicIntegralAlgebra K p) :=
  .equiv (tensorProductEquiv K p).toLinearEquiv

instance : IsTopologicalRing (PadicIntegralAlgebra K p) :=
  IsModuleTopology.isTopologicalRing ℤ_[p] _

instance : CompactSpace (PadicIntegralAlgebra K p) :=
  (TauCeti.ModuleTopology.equivFunHomeomorph
    (Module.Free.chooseBasis ℤ_[p] (PadicIntegralAlgebra K p))).symm.compactSpace

instance : T2Space (PadicIntegralAlgebra K p) :=
  TauCeti.ModuleTopology.t2Space (Module.Free.chooseBasis ℤ_[p] (PadicIntegralAlgebra K p))

/-- **The rank of the integral `p`-adic algebra.** `O_p` is free of rank `[K : ℚ]` over `ℤ_p`,
whatever the decomposition of `p` in `K`. In particular a scalar `a ∈ ℤ_p` has norm
`a ^ [K : ℚ]` in `O_p` (`Algebra.norm_algebraMap`). -/
@[simp]
theorem finrank_eq : Module.finrank ℤ_[p] (PadicIntegralAlgebra K p) = Module.finrank ℚ K := by
  rw [← (tensorProductEquiv K p).toLinearEquiv.finrank_eq, Module.finrank_baseChange,
    NumberField.RingOfIntegers.rank]

/-- The quotient `O_p ⧸ pᵏ O_p` has `p ^ (d k)` elements, where `d = [K : ℚ]`. -/
theorem natCard_quotient_span_pow (k : ℕ) :
    Nat.card (PadicIntegralAlgebra K p ⧸ Ideal.span {(p : PadicIntegralAlgebra K p)} ^ k) =
      p ^ (Module.finrank ℚ K * k) := by
  -- `O_p` is free of rank `d` over `ℤ_p`, so the quotient is `(ℤ_p ⧸ pᵏ) ^ d`.
  have hp0 : (p : ℤ_[p]) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [Ideal.span_singleton_pow, ← map_natCast (algebraMap ℤ_[p] (PadicIntegralAlgebra K p)),
    ← map_pow, TauCeti.natCard_quotient_span_singleton_algebraMap,
    PadicInt.natCard_quotient_span hp0, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one,
    finrank_eq, ← pow_mul, mul_comm]

/-- The inclusion `𝓞 K → O_p`, `x ↦ 1 ⊗ x`, is injective. -/
theorem algebraMap_ringOfIntegers_injective :
    Function.Injective (algebraMap (𝓞 K) (PadicIntegralAlgebra K p)) := by
  have h : ⇑(algebraMap (𝓞 K) (PadicIntegralAlgebra K p)) =
      tensorProductEquiv K p ∘ Algebra.TensorProduct.includeRight := by
    ext x
    simp
  rw [h]
  exact (tensorProductEquiv K p).injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap ℤ ℤ_[p]).injective_int)

/-- **The norm of a global integer.** The norm of `1 ⊗ x` over `ℤ_p` is the norm of `x` over `ℤ`,
that is, the norm `N_{K/ℚ}(x)` read in `ℤ_p`. -/
@[simp]
theorem norm_algebraMap_ringOfIntegers (x : 𝓞 K) :
    Algebra.norm ℤ_[p] (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x) = Algebra.norm ℤ x := by
  rw [← tensorProductEquiv_one_tmul, Algebra.norm_eq_of_algEquiv,
    TauCeti.Algebra.norm_baseChange_tmul, eq_intCast]

/-- **The norm of a global unit.** The image of a unit `u` of `𝓞 K` in `O_pˣ` has norm `N(u)`,
which is `±1`, read in `ℤ_pˣ`. -/
@[simp]
theorem normUnits_unitsMap_algebraMap (u : (𝓞 K)ˣ) :
    TauCeti.Algebra.normUnits ℤ_[p]
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* PadicIntegralAlgebra K p)
          u) =
      Units.map (Int.castRingHom ℤ_[p] : ℤ →* ℤ_[p]) (TauCeti.Algebra.normUnits ℤ u) :=
  Units.ext <| by simp

/-- **The norm as a product over embeddings.** Let `E` be a field of characteristic zero
over `ℤ_p` in which `K` splits, that is, with `[K : ℚ]` embeddings `σ : K → E`. Then the image in
`E` of the norm of `x ∈ O_p` is the product of the values at `x` of the maps
`O_p → E`, `a ⊗ y ↦ a σ(y)`.

This is a statement after scalar extension to `E`; `O_p` itself need not be a product of copies
of `ℤ_p`. -/
theorem algebraMap_norm_eq_prod_embeddings {E : Type*} [Field E] [CharZero E] [Algebra ℤ_[p] E]
    (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (x : PadicIntegralAlgebra K p) :
    algebraMap ℤ_[p] E (Algebra.norm ℤ_[p] x) =
      ∏ σ : K →+* E, liftEquiv K p E (σ.comp (algebraMap (𝓞 K) K)) x := by
  classical
  -- After base change to `E`, the characters indexed by embeddings identify `A` with a product.
  let A := E ⊗[ℤ_[p]] PadicIntegralAlgebra K p
  let χ : (K →+* E) → (A →ₐ[E] E) := fun σ ↦
    Algebra.TensorProduct.liftEquivRight ℤ_[p] E _ E
      (liftEquiv K p E (σ.comp (algebraMap (𝓞 K) K)))
  have hχ : Function.Injective χ :=
    (Equiv.injective _).comp <| (Equiv.injective _).comp fun _ _ h ↦
      IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) h
  have hdim : Module.finrank E A = Module.finrank ℚ K := by
    rw [Module.finrank_baseChange, finrank_eq]
  have hrank : Module.finrank E A ≤ Nat.card (K →+* E) := by
    simpa only [hdim, Nat.card_eq_fintype_card] using hE
  let e := AlgEquiv.ofBijective _ (TauCeti.AlgHom.pi_bijective_of_finrank_le_natCard χ hχ hrank)
  rw [← TauCeti.Algebra.norm_baseChange_tmul (A := E), ← Algebra.norm_eq_of_algEquiv e,
    TauCeti.Algebra.norm_pi]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  -- The character `χ σ` is `Algebra.TensorProduct.lift (Algebra.ofId E E) (liftEquiv K p E σ)`,
  -- so it sends `1 ⊗ x` to `1 * liftEquiv K p E σ x`.
  rw [AlgEquiv.ofBijective_apply, AlgHom.pi_apply, Algebra.norm_self, MonoidHom.id_apply]
  simp only [χ, Algebra.TensorProduct.liftEquivRight_apply]
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end NumberField

section PrincipalUnits

/-- The **principal unit group** `H_r = 1 + pʳ O_p` of the integral `p`-adic algebra: the units
congruent to `1` modulo the ideal generated by `p ^ r`. For `r = 0` it is all of `O_pˣ`. -/
noncomputable def principalUnits (r : ℕ) : Subgroup (PadicIntegralAlgebra K p)ˣ :=
  (Ideal.span {(p : PadicIntegralAlgebra K p)} ^ r).principalUnitGroup

/-- `H_r` is the principal unit group of the `r`-th power of the ideal generated by `p`. -/
theorem principalUnits_def (r : ℕ) :
    principalUnits K p r = (Ideal.span {(p : PadicIntegralAlgebra K p)} ^ r).principalUnitGroup :=
  (rfl)

variable {K p} in
/-- A unit lies in `H_r` exactly when `p ^ r` divides `u - 1`. -/
@[simp]
theorem mem_principalUnits_iff {r : ℕ} {u : (PadicIntegralAlgebra K p)ˣ} :
    u ∈ principalUnits K p r ↔
      (p : PadicIntegralAlgebra K p) ^ r ∣ (u : PadicIntegralAlgebra K p) - 1 := by
  rw [principalUnits_def, Ideal.mem_principalUnitGroup_span_singleton_pow]

/-- `H_r` is the kernel of reduction of units modulo the ideal generated by `p ^ r`. -/
theorem principalUnits_eq_ker (r : ℕ) :
    principalUnits K p r =
      (Units.map (Ideal.Quotient.mk
        (Ideal.span {(p : PadicIntegralAlgebra K p)} ^ r)).toMonoidHom).ker :=
  Ideal.principalUnitGroup_eq_ker_unitsMap _

@[simp]
theorem principalUnits_zero : principalUnits K p 0 = ⊤ := by
  simp [principalUnits]

/-- The principal unit groups decrease: `H_s ≤ H_r` when `r ≤ s`. -/
theorem principalUnits_antitone : Antitone (principalUnits K p) :=
  Ideal.principalUnitGroup_pow_antitone _

variable {K p} in
/-- **The `p`-th power map climbs the principal unit filtration.** For `s ≥ 1`, the `p`-th power
of a unit of `H_s = 1 + pˢ O_p` lies in `H_(s+1)`. -/
theorem pow_mem_principalUnits_succ {s : ℕ} (hs : s ≠ 0) {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p s) : u ^ p ∈ principalUnits K p (s + 1) :=
  Ideal.pow_mem_principalUnitGroup_pow_succ (Ideal.mem_span_singleton_self _) hs hu

variable {K p} in
/-- The restriction of a continuous weight to `H_s`, with values in `R`, is continuous. -/
theorem continuous_restrict_principalUnits {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {s : ℕ} :
    Continuous ((Units.coeHom R).comp ((κ : (PadicIntegralAlgebra K p)ˣ →* Rˣ).comp
      (principalUnits K p s).subtype)) :=
  Units.continuous_val.comp (κ.continuous.comp continuous_subtypeVal)

/-- The ideal of `O_p` generated by `p ^ r`, as a `ℤ_p`-submodule, is `pʳ ℤ_p • O_p`. -/
private theorem restrictScalars_span_pow (r : ℕ) :
    (Ideal.span {(p : PadicIntegralAlgebra K p)} ^ r).restrictScalars ℤ_[p] =
      Ideal.span {(p : ℤ_[p])} ^ r • (⊤ : Submodule ℤ_[p] (PadicIntegralAlgebra K p)) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]

variable [NumberField K]

/-- The ideal of `O_p` generated by `p ^ r` is open. -/
private theorem isOpen_span_pow (r : ℕ) :
    IsOpen ((Ideal.span {(p : PadicIntegralAlgebra K p)} ^ r : Ideal (PadicIntegralAlgebra K p)) :
      Set (PadicIntegralAlgebra K p)) := by
  have h : IsOpen ((Ideal.span {(p : ℤ_[p])} ^ r : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    rw [Ideal.span_singleton_pow]
    exact PadicInt.isOpen_span_pow r
  have h' := IsModuleTopology.isOpen_smul_top (M := PadicIntegralAlgebra K p) h
  rwa [← restrictScalars_span_pow, Submodule.coe_restrictScalars] at h'

/-- Each principal unit group `H_r` is open in `O_pˣ`. -/
theorem isOpen_principalUnits (r : ℕ) :
    IsOpen (principalUnits K p r : Set (PadicIntegralAlgebra K p)ˣ) :=
  Ideal.isOpen_principalUnitGroup (isOpen_span_pow K p r)

/-- Each principal unit group `H_r` has finite index in the compact group `O_pˣ`. -/
instance finiteIndex_principalUnits (r : ℕ) : (principalUnits K p r).FiniteIndex :=
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_principalUnits K p r)
  Subgroup.finiteIndex_of_finite_quotient

/-- The principal unit groups meet in the identity: a unit congruent to `1` modulo every power of
`p` is `1`. -/
theorem iInf_principalUnits : ⨅ r, principalUnits K p r = ⊥ := by
  refine eq_bot_iff.mpr fun u hu ↦ Subgroup.mem_bot.mpr <| Units.val_eq_one.mp <| sub_eq_zero.mp ?_
  have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := PadicIntegralAlgebra K p)
    (Ideal.span {(p : ℤ_[p])}) (Ideal.span_singleton_ne_top PadicInt.p_nonunit)
  rw [← Submodule.mem_bot ℤ_[p], ← h, Submodule.mem_iInf]
  intro r
  rw [← restrictScalars_span_pow, Submodule.restrictScalars_mem]
  exact Ideal.mem_principalUnitGroup.mp (Subgroup.mem_iInf.mp hu r)

/-- Each principal unit group `H_r` is compact, being an open, hence closed, subgroup of the
compact group `O_pˣ`. -/
theorem isCompact_principalUnits (r : ℕ) :
    IsCompact (principalUnits K p r : Set (PadicIntegralAlgebra K p)ˣ) :=
  (Subgroup.isClosed_of_isOpen _ (isOpen_principalUnits K p r)).isCompact

/-- The principal unit groups `H_r` form a basis of neighbourhoods of `1` in `O_pˣ`. -/
theorem hasBasis_nhds_one_principalUnits :
    (𝓝 (1 : (PadicIntegralAlgebra K p)ˣ)).HasBasis (fun _ ↦ True)
      fun r ↦ (principalUnits K p r : Set (PadicIntegralAlgebra K p)ˣ) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨r, _, hr⟩ ↦
    Filter.mem_of_superset ((isOpen_principalUnits K p r).mem_nhds (one_mem _)) hr⟩⟩
  have hdir : Directed (· ⊇ ·) fun r ↦ (principalUnits K p r : Set (PadicIntegralAlgebra K p)ˣ) :=
    fun i j ↦ ⟨max i j, principalUnits_antitone K p (le_max_left i j),
      principalUnits_antitone K p (le_max_right i j)⟩
  have hinter : ⋂ r, (principalUnits K p r : Set (PadicIntegralAlgebra K p)ˣ) = {1} := by
    rw [← Subgroup.coe_iInf, iInf_principalUnits, Subgroup.coe_bot]
  obtain ⟨r, hr⟩ := exists_subset_nhds_of_isCompact hdir (isCompact_principalUnits K p)
    (by rwa [hinter, nhdsSet_singleton])
  exact ⟨r, trivial, hr⟩

/-- The unit group `O_pˣ` is a nonarchimedean group: the open subgroups `H_r` form a basis of
neighbourhoods of `1`. Each `H_r` is then totally disconnected, by
`NonarchimedeanGroup.instTotallySeparated`. -/
instance : NonarchimedeanGroup (PadicIntegralAlgebra K p)ˣ where
  is_nonarchimedean U hU := by
    obtain ⟨r, -, hr⟩ := (hasBasis_nhds_one_principalUnits K p).mem_iff.mp hU
    exact ⟨⟨principalUnits K p r, isOpen_principalUnits K p r⟩, hr⟩

/-- Each principal unit group `H_r` is a compact group. -/
instance (r : ℕ) : CompactSpace (principalUnits K p r) :=
  isCompact_iff_compactSpace.mp (isCompact_principalUnits K p r)

variable {K p} in
/-- The `p`-power powers of a principal unit `u ∈ H_1` tend to `1`: `u ^ p ^ n ∈ H_(n + 1)`. -/
theorem tendsto_pow_prime_pow_of_mem_principalUnits {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p 1) : Tendsto (fun n ↦ u ^ p ^ n) atTop (𝓝 1) := by
  refine (hasBasis_nhds_one_principalUnits K p).tendsto_right_iff.mpr fun r _ ↦ ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [principalUnits, pow_one] at hu
  have h : u ^ p ^ n ∈ principalUnits K p (n + 1) := by
    rw [principalUnits]
    exact Ideal.pow_pow_mem_principalUnitGroup_pow (Ideal.mem_span_singleton_self _) hu n
  exact principalUnits_antitone K p (by omega : r ≤ n + 1) h

end PrincipalUnits

/-! ### The continuous norm on `O_pˣ` -/

section NormUnits

/-- The **continuous norm on units** `N_p : O_pˣ →ₜ* ℤ_pˣ`, given by `TauCeti.Algebra.normUnits`
equipped with continuity from the module topology on `O_p`. -/
noncomputable def normUnitsContinuous : (PadicIntegralAlgebra K p)ˣ →ₜ* ℤ_[p]ˣ :=
  ContinuousMonoidHom.unitsMap
    ⟨Algebra.norm ℤ_[p], TauCeti.continuous_algebraNorm ℤ_[p] (PadicIntegralAlgebra K p)⟩

variable {K p}

@[simp]
theorem toMonoidHom_normUnitsContinuous :
    (normUnitsContinuous K p : (PadicIntegralAlgebra K p)ˣ →* ℤ_[p]ˣ) =
      TauCeti.Algebra.normUnits ℤ_[p] :=
  MonoidHom.ext fun x ↦ Units.ext <| by simp [normUnitsContinuous]

@[simp]
theorem coe_normUnitsContinuous_apply (x : (PadicIntegralAlgebra K p)ˣ) :
    (normUnitsContinuous K p x : ℤ_[p]) = Algebra.norm ℤ_[p] (x : PadicIntegralAlgebra K p) := by
  simp [normUnitsContinuous]

/-- The norm maps the principal unit group `H_r = 1 + pʳ O_p` into the principal unit group
`1 + pʳ ℤ_p`. -/
theorem normUnitsContinuous_mem_unitsPrincipal {r : ℕ} {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p r) :
    normUnitsContinuous K p u ∈ TauCeti.unitsPrincipal p r := by
  rw [TauCeti.mem_unitsPrincipal_iff, coe_normUnitsContinuous_apply, ← Ideal.mem_span_singleton]
  have h1 : (1 : ℤ_[p]) = Algebra.norm ℤ_[p] (1 : PadicIntegralAlgebra K p) :=
    (map_one (Algebra.norm ℤ_[p] : PadicIntegralAlgebra K p →* ℤ_[p])).symm
  rw [h1]
  refine Algebra.norm_sub_norm_mem_of_sub_mem_map ?_
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.mem_span_singleton]
  exact mem_principalUnits_iff.mp hu

section NumberField

variable [NumberField K]

/-- On a scalar unit `a ∈ ℤ_pˣ`, the norm is `a ^ [K : ℚ]`. -/
@[simp]
theorem normUnitsContinuous_unitsMap_algebraMap_padicInt (a : ℤ_[p]ˣ) :
    normUnitsContinuous K p
        (Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) a) =
      a ^ Module.finrank ℚ K := by
  rw [← finrank_eq K p]
  exact (DFunLike.congr_fun (toMonoidHom_normUnitsContinuous (K := K) (p := p)) _).trans
    (TauCeti.Algebra.normUnits_unitsMap_algebraMap ℤ_[p] a)

/-- The norm of `-1 ∈ O_pˣ` is `(-1) ^ [K : ℚ]`. -/
@[simp]
theorem normUnitsContinuous_neg_one :
    normUnitsContinuous K p (-1) = (-1 : ℤ_[p]ˣ) ^ Module.finrank ℚ K := by
  have h : (-1 : (PadicIntegralAlgebra K p)ˣ) =
      Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) (-1) :=
    Units.ext (by simp)
  rw [h, normUnitsContinuous_unitsMap_algebraMap_padicInt]

/-- On the image of a global unit `u ∈ (𝓞 K)ˣ`, the norm is `N_{K/ℚ}(u)` read in `ℤ_pˣ`. -/
@[simp]
theorem normUnitsContinuous_unitsMap_algebraMap_ringOfIntegers (u : (𝓞 K)ˣ) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      Units.map (Int.castRingHom ℤ_[p] : ℤ →* ℤ_[p]) (TauCeti.Algebra.normUnits ℤ u) :=
  (DFunLike.congr_fun (toMonoidHom_normUnitsContinuous (K := K) (p := p)) _).trans
    (normUnits_unitsMap_algebraMap K p u)

/-- A global unit of norm `1` has norm `1` in `O_pˣ`. -/
theorem normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = 1 :=
  Units.ext <| by simp [hu]

/-- A global unit of norm `-1` has norm `-1` in `O_pˣ`. -/
theorem normUnitsContinuous_unitsMap_algebraMap_eq_neg_one_of_norm_eq_neg_one {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = -1) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = -1 :=
  Units.ext <| by simp [hu]

/-- A totally positive global unit has norm `1` in `O_pˣ`. -/
theorem normUnitsContinuous_unitsMap_algebraMap_eq_one_of_isTotallyPositive {u : (𝓞 K)ˣ}
    (hu : NumberField.IsTotallyPositive ((u : 𝓞 K) : K)) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = 1 :=
  normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one
    (Units.norm_eq_one_of_isTotallyPositive u hu)

/-- A global unit congruent to `1` modulo an integer `N` not dividing `2` (in particular any
`N ≥ 4`) has norm `1` in `O_pˣ`, with no total-positivity or prime-to-`p` hypothesis. -/
theorem normUnitsContinuous_unitsMap_algebraMap_eq_one_of_congruent_one {u : (𝓞 K)ˣ} {N : ℤ}
    (hN : ¬ N ∣ (2 : ℤ)) (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = 1 :=
  normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one
    (Units.norm_eq_one_of_congruent_one u hN hu)

end NumberField

end NormUnits

section Rat

/-- For `K = ℚ`, the integral `p`-adic algebra `ℤ_p ⊗[ℤ] 𝓞 ℚ` is canonically isomorphic as a
`ℤ_p`-algebra to `ℤ_p`. -/
noncomputable def ratAlgEquiv : PadicIntegralAlgebra ℚ p ≃ₐ[ℤ_[p]] ℤ_[p] :=
  (tensorProductEquiv ℚ p).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl Rat.ringOfIntegersEquiv.toIntAlgEquiv).trans
      (Algebra.TensorProduct.rid ℤ ℤ_[p] ℤ_[p])

@[simp]
theorem ratAlgEquiv_symm_apply (a : ℤ_[p]) :
    (ratAlgEquiv p).symm a = algebraMap ℤ_[p] (PadicIntegralAlgebra ℚ p) a := by
  simpa using (ratAlgEquiv p).symm.commutes a

@[simp]
theorem ratAlgEquiv_algebraMap_ringOfIntegers (x : 𝓞 ℚ) :
    ratAlgEquiv p (algebraMap (𝓞 ℚ) (PadicIntegralAlgebra ℚ p) x) =
      (Rat.ringOfIntegersEquiv x : ℤ_[p]) := by
  rw [← tensorProductEquiv_one_tmul]
  simp [ratAlgEquiv, -tensorProductEquiv_tmul]

/-- For `K = ℚ`, the continuous isomorphism of unit groups `O_pˣ ≃ₜ* ℤ_pˣ`. -/
noncomputable def ratUnitsEquiv : (PadicIntegralAlgebra ℚ p)ˣ ≃ₜ* ℤ_[p]ˣ :=
  Units.mapContinuousMulEquiv
    { toMulEquiv := (ratAlgEquiv p).toMulEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (ratAlgEquiv p).toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap (ratAlgEquiv p).symm.toLinearMap }

@[simp]
theorem coe_ratUnitsEquiv_apply (x : (PadicIntegralAlgebra ℚ p)ˣ) :
    (ratUnitsEquiv p x : ℤ_[p]) = ratAlgEquiv p x := by
  simp only [ratUnitsEquiv, Units.mapContinuousMulEquiv_apply, Units.coe_map,
    MonoidHom.coe_ofClass, ContinuousMulEquiv.coe_toMulEquiv]
  -- The continuous equivalence uses the forward function of ratAlgEquiv by construction.
  rfl

@[simp]
theorem coe_ratUnitsEquiv_symm_apply (a : ℤ_[p]ˣ) :
    ((ratUnitsEquiv p).symm a : PadicIntegralAlgebra ℚ p) =
      algebraMap ℤ_[p] (PadicIntegralAlgebra ℚ p) a := by
  apply (ratAlgEquiv p).injective
  rw [← coe_ratUnitsEquiv_apply, ContinuousMulEquiv.apply_symm_apply, AlgEquiv.commutes]
  simp

/-- For `K = ℚ`, the continuous norm on `O_pˣ` is the canonical identification `O_pˣ ≃ₜ* ℤ_pˣ`. -/
@[simp]
theorem normUnitsContinuous_rat (x : (PadicIntegralAlgebra ℚ p)ˣ) :
    normUnitsContinuous ℚ p x = ratUnitsEquiv p x := by
  refine Units.ext ?_
  rw [coe_normUnitsContinuous_apply, coe_ratUnitsEquiv_apply,
    ← Algebra.norm_eq_of_algEquiv (ratAlgEquiv p), Algebra.norm_self, MonoidHom.id_apply]

end Rat

end PadicIntegralAlgebra

end TauCeti.NumberField
