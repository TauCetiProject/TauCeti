/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

import TauCeti.Algebra.FreeAlgebra
import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
import TauCeti.QuantumGroups.QuantumInteger.DividedPowerMap

/-!
# Quantized enveloping algebras under homomorphisms of the field of parameters

Let `σ : K →+* L` be a homomorphism of fields with `σ q = q'`. This file constructs the ring
homomorphism from the quantized enveloping algebra over `K` at `q` to the one over `L` at `q'` that
is `σ` on scalars and sends each generator to its namesake. There is no hypothesis on `q`: the
radical of Lusztig's form over `K` is sent into the radical over `L`. The construction is
functorial in `σ`. Since `σ` is an argument and not an instance, `L` may be `K` itself with a
nontrivial endomorphism, such as `v ↦ -v` on `ℚ(v)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom`: the ring homomorphism attached to `σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.mapAlg`: the same map as a homomorphism of `K`-algebras,
  when `L` is a `K`-algebra and `σ` is its algebra map.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_id`,
  `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_mapRingHom`: functoriality.
* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_map`: compatibility with the maps attached to
  morphisms of Cartan data.
* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_quantumDividedPower`,
  `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_toralBinomial`: the values on divided powers and
  on toral binomials.
-/

public section

noncomputable section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

section Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {q : K} {q' : L}

/-- Elements of an `L`-algebra that satisfy the relations in the radical over `L` satisfy those in
the radical over `K`. -/
private theorem lift_eq_zero_of_mem_halfRadical {A : Type*} [Ring A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] (hq : algebraMap K L q = q') {g : ι → A}
    (hg : ∀ x ∈ halfRadical (cartanBraiding D q'), FreeAlgebra.lift L g x = 0)
    {x : FreeAlgebra K ι} (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K g x = 0 := by
  have hχ : (fun i j => algebraMap K L (cartanBraiding D q i j)) = cartanBraiding D q' := by
    ext i j
    simp [← hq]
  have h : ((FreeAlgebra.lift L g).restrictScalars K).comp
      (FreeAlgebra.lift K (FreeAlgebra.ι L)) = FreeAlgebra.lift K g := by
    simpa only [Function.comp_def, AlgHom.restrictScalars_apply, FreeAlgebra.lift_ι_apply] using
      FreeAlgebra.comp_lift ((FreeAlgebra.lift L g).restrictScalars K) (FreeAlgebra.ι L)
  rw [← h]
  exact hg _ (hχ ▸ lift_ι_mem_halfRadical L (cartanBraiding D q) hx)

/-- For a field extension `L` of `K` taking `q` to `q'`, the homomorphism of `K`-algebras from the
quantized enveloping algebra over `K` at `q` to the one over `L` at `q'`, generator for generator.
Its values are those of `mapRingHom`, by `mapAlg_apply`. -/
def mapAlg (hq : algebraMap K L q = q') :
    QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D q' :=
  lift
    { e := e D q'
      f := f D q'
      k := k D q'
      k_zero := k_zero D q'
      k_mul_k := k_mul_k D q'
      conjugate_e := fun y i => by
        rw [k_mul_e_mul_k_neg, ← hq, ← map_zpow₀, algebraMap_smul]
      conjugate_f := fun y i => by
        rw [k_mul_f_mul_k_neg, ← hq, ← map_zpow₀, algebraMap_smul]
      commutator_self := fun i => by
        rw [e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def]
        simp only [← hq, ← map_pow, ← map_inv₀, ← map_sub, algebraMap_smul]
      commutator_ne := fun hij => e_mul_f_sub_f_mul_e_of_ne D q' hij
      radical_e := fun _ => lift_eq_zero_of_mem_halfRadical hq
        fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical
      radical_f := fun _ => lift_eq_zero_of_mem_halfRadical hq
        fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical }

end Algebra

variable {K L M : Type*} [Field K] [Field L] [Field M] {q : K} {q' : L} {q'' : M}

/-- For a homomorphism `σ : K →+* L` of fields with `σ q = q'`, the ring homomorphism from the
quantized enveloping algebra over `K` at `q` to the one over `L` at `q'` that is `σ` on scalars and
sends each generator to its namesake. -/
def mapRingHom (σ : K →+* L) (hq : σ q = q') :
    QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q' :=
  letI := σ.toAlgebra
  (mapAlg (K := K) (L := L) hq).toRingHom

@[simp] theorem mapAlg_apply [a : Algebra K L] (hq : algebraMap K L q = q')
    (x : QuantizedEnvelopingAlgebra D q) : mapAlg hq x = mapRingHom (algebraMap K L) hq x := by
  simp only [mapRingHom]
  rw! [toAlgebra_algebraMap]
  rfl

variable (σ : K →+* L) (hq : σ q = q')

@[simp] theorem mapRingHom_e (i : ι) : mapRingHom σ hq (e D q i) = e D q' i := by
  let := σ.toAlgebra
  exact lift_e _ i
@[simp] theorem mapRingHom_f (i : ι) : mapRingHom σ hq (f D q i) = f D q' i := by
  let := σ.toAlgebra
  exact lift_f _ i
@[simp] theorem mapRingHom_k (y : Y) : mapRingHom σ hq (k D q y) = k D q' y := by
  let := σ.toAlgebra
  exact lift_k _ y
@[simp] theorem mapRingHom_simpleK (i : ι) :
    mapRingHom σ hq (simpleK D q i) = simpleK D q' i := by
  rw [simpleK_def, mapRingHom_k, ← simpleK_def]
@[simp] theorem mapRingHom_simpleKInv (i : ι) :
    mapRingHom σ hq (simpleKInv D q i) = simpleKInv D q' i := by
  rw [simpleKInv_def, mapRingHom_k, ← simpleKInv_def]
@[simp] theorem mapRingHom_normalizedE (i : ι) :
    mapRingHom σ hq (normalizedE D q i) = normalizedE D q' i := by
  rw [normalizedE_def, map_mul, mapRingHom_simpleKInv, mapRingHom_e, ← normalizedE_def]
@[simp] theorem mapRingHom_normalizedF (i : ι) :
    mapRingHom σ hq (normalizedF D q i) = normalizedF D q' i := by
  rw [normalizedF_def, map_mul, mapRingHom_f, mapRingHom_simpleK, ← normalizedF_def]

/-- The homomorphism `mapRingHom σ` is semilinear along `σ`. -/
@[simp] theorem mapRingHom_smul (c : K) (x : QuantizedEnvelopingAlgebra D q) :
    mapRingHom σ hq (c • x) = σ c • mapRingHom σ hq x := by
  let := σ.toAlgebra
  exact (map_smul (mapAlg (D := D) (K := K) (L := L) hq) c x).trans (algebraMap_smul L c _).symm

@[simp] theorem mapRingHom_algebraMap (c : K) :
    mapRingHom σ hq (algebraMap K (QuantizedEnvelopingAlgebra D q) c) =
      algebraMap L (QuantizedEnvelopingAlgebra D q') (σ c) := by
  rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The identity of `K` induces the identity of the quantized enveloping algebra. -/
@[simp] theorem mapRingHom_id (hq : RingHom.id K q = q) :
    mapRingHom (D := D) (RingHom.id K) hq = RingHom.id _ := by
  ext x
  induction x using QuantizedEnvelopingAlgebra.induction with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | _ => simp

/-- The maps attached to two composable homomorphisms of fields compose to the map attached to the
composite. -/
@[simp] theorem mapRingHom_mapRingHom (τ : L →+* M) (hq' : τ q' = q'')
    (x : QuantizedEnvelopingAlgebra D q) :
    mapRingHom τ hq' (mapRingHom σ hq x) =
      mapRingHom (τ.comp σ) (by rw [RingHom.comp_apply, hq, hq']) x := by
  induction x using QuantizedEnvelopingAlgebra.induction with
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | _ => simp

/-- The maps attached to homomorphisms of fields commute with the maps `map φ` attached to morphisms
of Cartan data. -/
theorem mapRingHom_map {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (φ : CartanDatum.Hom D D') (x : QuantizedEnvelopingAlgebra D q) :
    mapRingHom σ hq (map φ q x) = map φ q' (mapRingHom σ hq x) := by
  induction x using QuantizedEnvelopingAlgebra.induction with
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | _ => simp

/-- The homomorphism `mapRingHom σ` sends the divided powers of `x` at a parameter `t` to the
divided powers of the image of `x` at `σ t`. -/
@[simp] theorem mapRingHom_quantumDividedPower (t : K) (x : QuantizedEnvelopingAlgebra D q)
    (n : ℕ) : mapRingHom σ hq (quantumDividedPower t x n) =
      quantumDividedPower (σ t) (mapRingHom σ hq x) n :=
  map_quantumDividedPower_of_map_smul σ _ (mapRingHom_smul σ hq) t x n

/-- The homomorphism `mapRingHom σ` sends the toral binomial `[K_y; c choose m]` at a parameter `u`
to the one at `σ u`. -/
@[simp] theorem mapRingHom_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    mapRingHom σ hq (toralBinomial D q u y c m) = toralBinomial D q' (σ u) y c m := by
  induction m with
  | zero => simp
  | succ m ih => simp [toralBinomial_succ, ih]

/-- The homomorphism `mapRingHom σ` sends the simple toral binomial `[Kᵢ; 0 choose m]` at `qᵢ` to
the one at `q'ᵢ`. -/
@[simp] theorem mapRingHom_simpleToralBinomial (i : ι) (m : ℕ) :
    mapRingHom σ hq (simpleToralBinomial D q i m) = simpleToralBinomial D q' i m := by
  rw [simpleToralBinomial_def, mapRingHom_toralBinomial, map_pow, hq, ← simpleToralBinomial_def]

end QuantizedEnvelopingAlgebra

end TauCeti
