/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.LinearAlgebra.TensorPower.ZPow.TensorPower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.TensorPower

/-!
# The finite Tate twists `ℤ/n(j)` of a field and their primitive-root bases

For a field `K`, a natural number `n` and an integer `j`, the **finite Tate twist**
`ℤ/n(j) = μₙ^{⊗j}` is `TauCeti.FiniteTateTwist K n j`, the integer tensor power over `ℤ/n`
(`TauCeti.tensorZPow`) of the `n`-th roots of unity `μₙ = KummerCoeff K n` of a separable closure
of `K`. It is a discrete module over the absolute Galois group `G_K`, which acts through the `j`-th
power of the cyclotomic character modulo `n`, and it comes with the canonical identifications
`ℤ/n(0) = ℤ/n`, `ℤ/n(1) = μₙ`, `ℤ/n(i) ⊗ ℤ/n(j) = ℤ/n(i + j)` and `ℤ/n(-j) = ℤ/n(j)^∨`, all of them
equivariant.

In general `ℤ/n(j)` has no preferred generator. A primitive `n`-th root of unity `ζ ∈ K` selects one
in every weight at once: this file constructs the **primitive-root trivialization**

```text
τ_{ζ,j} : ℤ/n ≃ ℤ/n(j),   1 ↦ ζ^{⊗j}
```

for every integer `j`, where `ζ^{⊗j}` is `ζ ⊗ ⋯ ⊗ ζ` for `j ≥ 0` and the tensor power of the dual
basis vector for `j ≤ 0`. These maps are coherent: `τ_{ζ,0}` is the identity of `ℤ/n`, `τ_{ζ,1}` is
`i ↦ ζ ^ i`, `τ_{ζ,i} ⊗ τ_{ζ,j} = τ_{ζ,i+j}`, and `τ_{ζ,-j}` is dual to `τ_{ζ,j}`. They depend on
`ζ`: for a unit `u` of `ℤ/n`, `τ_{ζ^u,j} = τ_{ζ,j} ∘ (u ^ j ·)`. As `ζ` lies in `K`, the Galois
action on every `ℤ/n(j)` is then trivial.

## Main definitions

* `TauCeti.FiniteTateTwist`: the discrete Galois module `ℤ/n(j)`.
* `TauCeti.kummerCoeffTrivialization`: the trivialization `ℤ/n ≃ μₙ`, `i ↦ ζ ^ i`.
* `TauCeti.tateTwistTrivialization`: the primitive-root trivialization `τ_{ζ,j} : ℤ/n ≃ ℤ/n(j)`.
* `TauCeti.tateTwistIso`: the isomorphism of Galois modules `ℤ/n(i) ≅ ℤ/n(j)` selected by `ζ`.
* `TauCeti.tensorPowerToTateTwist`, `TauCeti.tensorPowerTateTwistEquiv`: the comparison of `ℤ/n(h)`
  with the coefficient module `μₙ^{⊗h}` of the Galois symbol, a tensor power over `ℤ`.

## Main results

* `TauCeti.FiniteTateTwist.smul_eq_modularCyclotomicCharacter_zpow_smul`: the Galois action on
  `ℤ/n(j)` is the `j`-th power of the cyclotomic character.
* `TauCeti.smul_finiteTateTwist_eq_self`: the action is trivial when `ζ ∈ K`.
* `TauCeti.tateTwistTrivialization_zero`, `TauCeti.tateTwistTrivialization_one`,
  `TauCeti.tateTwistTrivialization_natCast_one`, `TauCeti.tateTwistTrivialization_neg_natCast_one`:
  the values of `τ_{ζ,j}`.
* `TauCeti.congr_tateTwistTrivialization_trans_mulEquiv`: `τ_{ζ,i} ⊗ τ_{ζ,j} = τ_{ζ,i+j}`.
* `TauCeti.dualEquiv_tateTwistTrivialization`: the bases in weights `-j` and `j` are dual.
* `TauCeti.tateTwistTrivialization_pow_apply`, `TauCeti.tateTwistTrivialization_pow_symm_apply`: the
  root-change formulas.
* `TauCeti.tensorPowerToTateTwist_bijective`: `μₙ^{⊗h} = ℤ/n(h)` for `h ≥ 1`.

## References

* C. A. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS (2013), Chapter III, 6.10,
  for the twists `μₙ^{⊗j}` and their trivialization when the field contains a primitive root.
* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, for the
  coefficient modules `μₙ^{⊗j}`.
-/

public section

noncomputable section

namespace TauCeti

open tensorZPow

variable (K : Type*) [Field K] (n : ℕ)

/-- **The finite Tate twist `ℤ/n(j) = μₙ^{⊗j}`** of a field `K`, for an integer `j`: the integer
tensor power over `ℤ/n` of the `n`-th roots of unity of a separable closure of `K`. -/
abbrev FiniteTateTwist (j : ℤ) : Type _ := tensorZPow (ZMod n) (KummerCoeff K n) j

variable {K n} {i j : ℤ}

/-! ### The Galois action -/

/-- **`μₙ` is free of rank one over `ℤ/n`** for `n` invertible in `K`. -/
instance nonempty_zmodLinearEquiv_kummerCoeff [NeZero (n : K)] :
    Nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :=
  ⟨(kummerCoeffAddEquivZMod (NeZero.ne (n : K)).isUnit).symm.toLinearEquiv (ZMod.map_smul _)⟩

namespace FiniteTateTwist

/-- **The Galois action on `ℤ/n(j)`** is induced by the action on `μₙ`. -/
instance : DistribMulAction (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) :=
  DistribMulAction.compHom _ ((mapAut (ZMod n) (KummerCoeff K n) j).comp
    (DistribMulAction.toModuleAut (ZMod n) (KummerCoeff K n)))

theorem smul_def (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j) :
    g • x = map j (DistribMulAction.toLinearEquiv (ZMod n) (KummerCoeff K n) g) x :=
  -- the action is `DistribMulAction.compHom` along `mapAut`
  DFunLike.congr_fun (mapAut_apply _) x

/-- The coordinate of `g • x` in the trivialization `e` of `μₙ` is the coordinate of `x` in the
trivialization `g⁻¹ ∘ e`. -/
theorem val_smul_apply (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j)
    (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :
    (g • x).val e = x.val (e.trans (DistribMulAction.toLinearEquiv _ _ g).symm) := by
  rw [smul_def, map_apply]

/-- If `g` acts on `μₙ` as multiplication by the unit `u` of `ℤ/n`, then it acts on `ℤ/n(j)` as
multiplication by `u ^ j`. -/
theorem smul_eq_zpow_smul {g : AbsoluteGaloisGroup K} {u : (ZMod n)ˣ}
    (h : ∀ x : KummerCoeff K n, g • x = u • x) (x : FiniteTateTwist K n j) :
    g • x = u ^ j • x :=
  (smul_def g x).trans (map_eq_zpow_smul h x)

instance : DiscreteTopology (FiniteTateTwist K n j) := by
  cases isEmpty_or_nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) with
  | inl h => exact inferInstance
  | inr h =>
    obtain ⟨e⟩ := h
    exact .of_continuous_injective (f := fun x : FiniteTateTwist K n j ↦ x.val e)
      ((continuous_apply e).comp continuous_subtypeVal) fun _ _ ↦ ext_of_apply_eq e

/-- **`ℤ/n(j)` is a discrete Galois module**: an automorphism fixing a generator of `μₙ` acts
trivially on `ℤ/n(j)`. -/
instance : ContinuousSMul (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ by
    cases isEmpty_or_nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) with
    | inl h =>
      have hx : (MulAction.stabilizer (AbsoluteGaloisGroup K) x : Set (AbsoluteGaloisGroup K)) =
          Set.univ := Set.eq_univ_of_forall fun g ↦ Subsingleton.elim (g • x) x
      rw [hx]
      exact isOpen_univ
    | inr h =>
      obtain ⟨e⟩ := h
      refine Subgroup.isOpen_mono (fun g hg ↦ ?_)
        (stabilizer_isOpen (AbsoluteGaloisGroup K) (e 1))
      have h1 (y : KummerCoeff K n) : g • y = (1 : (ZMod n)ˣ) • y := by
        obtain ⟨r, rfl⟩ := e.surjective y
        rw [one_smul, ← mul_one r, ← smul_eq_mul, map_smul, smul_comm,
          MulAction.mem_stabilizer_iff.1 hg]
      rw [MulAction.mem_stabilizer_iff, smul_eq_zpow_smul h1, one_zpow, one_smul]

/-- **`G_K` acts on `ℤ/n(j)` through the `j`-th power of the cyclotomic character** modulo `n`. -/
theorem smul_eq_modularCyclotomicCharacter_zpow_smul [NeZero n] [NeZero (n : K)]
    (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j) :
    g • x = modularCyclotomicCharacter (SeparableClosure K)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n)
        g.toRingEquiv ^ j • x := by
  refine smul_eq_zpow_smul (fun y ↦ KummerCoeff.ext ?_) x
  have h := modularCyclotomicCharacter.spec (SeparableClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) g.toRingEquiv
    y.toMul.property
  have hu (u : (ZMod n)ˣ) : u • y = (u : ZMod n).val • y := by
    rw [Units.smul_def, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]
  rw [hu]
  simpa using h

/-- `G_K` acts trivially on `ℤ/n(0)`. -/
@[simp]
theorem smul_weight_zero (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n 0) : g • x = x := by
  cases isEmpty_or_nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    obtain ⟨r, rfl⟩ := (zeroEquiv (ZMod n) (KummerCoeff K n)).surjective x
    rw [smul_def, map_zeroEquiv]

/-- The identification `μₙ = ℤ/n(1)` is equivariant. -/
@[simp]
theorem oneEquiv_smul [NeZero (n : K)] (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n) :
    oneEquiv (ZMod n) (KummerCoeff K n) (g • x) = g • oneEquiv (ZMod n) (KummerCoeff K n) x := by
  rw [smul_def, map_oneEquiv, DistribMulAction.toLinearEquiv_apply]

/-- The multiplication `ℤ/n(i) × ℤ/n(j) → ℤ/n(i + j)` is equivariant. -/
theorem mul_smul_smul (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n i)
    (y : FiniteTateTwist K n j) :
    mul (ZMod n) (KummerCoeff K n) i j (g • x) (g • y) =
      g • mul (ZMod n) (KummerCoeff K n) i j x y := by
  rw [smul_def, smul_def, smul_def, tensorZPow.map_mul]

/-- The pairing `ℤ/n(-j) × ℤ/n(j) → ℤ/n` is Galois invariant. -/
@[simp]
theorem dualEquiv_smul_smul [NeZero (n : K)] (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n (-j)) (y : FiniteTateTwist K n j) :
    dualEquiv (ZMod n) (KummerCoeff K n) j (g • x) (g • y) =
      dualEquiv (ZMod n) (KummerCoeff K n) j x y := by
  rw [smul_def, smul_def, dualEquiv_map_map]

end FiniteTateTwist

/-- The group `μ₀` of all units of the separable closure is not infinite cyclic, as each of its
elements is a square or each of its elements is a cube. -/
private theorem isEmpty_zmodLinearEquiv_kummerCoeff_zero :
    IsEmpty (ZMod 0 ≃ₗ[ZMod 0] KummerCoeff K 0) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℕ, 2 ≤ m ∧ (m : SeparableClosure K) ≠ 0 := by
    by_cases h2 : ((2 : ℕ) : SeparableClosure K) = 0
    · refine ⟨3, by norm_num, fun h3 ↦ one_ne_zero (α := SeparableClosure K) ?_⟩
      push_cast at h2 h3
      linear_combination h3 - h2
    · exact ⟨2, le_rfl, h2⟩
  have : NeZero (m : SeparableClosure K) := ⟨hm0⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq
    (((e 1).toMul : (SeparableClosure K)ˣ) : SeparableClosure K) m
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (e 1).toMul.val.ne_zero (by rw [← hz, zero_pow (by omega)])
  let y : KummerCoeff K 0 := Additive.ofMul ⟨Units.mk0 z hz0, by simp⟩
  have hy : m • y = e 1 := KummerCoeff.ext (by simpa [y] using hz)
  have h1 : (m : ZMod 0) * e.symm y = 1 := by
    rw [← nsmul_eq_mul]
    exact (map_nsmul e.symm m y).symm.trans (by rw [hy, LinearEquiv.symm_apply_apply])
  have := (Nat.coprime_zero_right m).1 ((ZMod.isUnit_iff_coprime m 0).1 (.of_mul_eq_one _ h1))
  omega

/-- **`G_K` acts trivially on `ℤ/n(j)`** when `K` contains a primitive `n`-th root of unity. -/
theorem smul_finiteTateTwist_eq_self {ζ : K} (hζ : IsPrimitiveRoot ζ n) (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n j) : g • x = x := by
  obtain rfl | hn := eq_or_ne n 0
  · have := isEmpty_zmodLinearEquiv_kummerCoeff_zero (K := K)
    exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    rw [FiniteTateTwist.smul_eq_zpow_smul (u := 1) (fun y ↦ by
      rw [one_smul, smul_kummerCoeff_eq_self hζ]) x, one_zpow, one_smul]

/-! ### The basis of a primitive root of unity -/

section PrimitiveRoot

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- The trivialization `ℤ/n ≃ μₙ`, `i ↦ ζ ^ i`, of a primitive `n`-th root of unity `ζ ∈ K`. -/
def kummerCoeffTrivialization : ZMod n ≃ₗ[ZMod n] KummerCoeff K n :=
  ((hζ.isUnit_unit (NeZero.ne n)).map_of_injective (Units.map_injective
    (algebraMap K (SeparableClosure K)).injective)).zmodEquivRootsOfUnity.toLinearEquiv
      (ZMod.map_smul _)

/-- The trivialization of `μₙ` attached to `ζ` sends the class of an integer `k` to `ζ ^ k`. -/
@[simp]
theorem coe_toMul_kummerCoeffTrivialization_intCast (k : ℤ) :
    (((kummerCoeffTrivialization hζ (k : ZMod n)).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) = algebraMap K (SeparableClosure K) ζ ^ k := by
  rw [kummerCoeffTrivialization, AddEquiv.coe_toLinearEquiv,
    IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_intCast]
  simp

/-- **The primitive-root trivialization** `τ_{ζ,j} : ℤ/n ≃ ℤ/n(j)` of a primitive `n`-th root of
unity `ζ ∈ K`, for every integer `j`. It sends `1` to the basis vector `ζ^{⊗j}`. -/
def tateTwistTrivialization (j : ℤ) : ZMod n ≃ₗ[ZMod n] FiniteTateTwist K n j :=
  trivialization (kummerCoeffTrivialization hζ) j

theorem tateTwistTrivialization_def (j : ℤ) :
    tateTwistTrivialization hζ j = trivialization (kummerCoeffTrivialization hζ) j :=
  (rfl)

/-- **The weight-zero formula**: `τ_{ζ,0}` is the canonical identification `ℤ/n = ℤ/n(0)`, for
every primitive root `ζ`. -/
theorem tateTwistTrivialization_zero [NeZero (n : K)] :
    tateTwistTrivialization hζ 0 = zeroEquiv (ZMod n) (KummerCoeff K n) :=
  trivialization_zero _

/-- **The weight-one formula**: under `μₙ = ℤ/n(1)`, the map `τ_{ζ,1}` is `i ↦ ζ ^ i`. -/
theorem tateTwistTrivialization_one [NeZero (n : K)] :
    tateTwistTrivialization hζ 1 =
      (kummerCoeffTrivialization hζ).trans (oneEquiv (ZMod n) (KummerCoeff K n)) :=
  trivialization_one _

/-- **The weight-one formula through Mathlib's primitive-root maps**: `τ_{ζ,1}` is
`IsPrimitiveRoot.zmodEquivZPowers`, the identification of `ℤ/n` with the powers of `ζ` in `Kˣ`,
followed by the embedding of `K` in its separable closure. -/
theorem coe_toMul_oneEquiv_symm_tateTwistTrivialization_one [NeZero (n : K)] (x : ZMod n) :
    (((oneEquiv (ZMod n) (KummerCoeff K n)).symm (tateTwistTrivialization hζ 1 x)).toMul :
      (SeparableClosure K)ˣ) = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom
        (((hζ.isUnit_unit (NeZero.ne n)).zmodEquivZPowers x).toMul : Kˣ) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  refine Units.ext ?_
  rw [tateTwistTrivialization_one, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    coe_toMul_kummerCoeffTrivialization_intCast, IsPrimitiveRoot.zmodEquivZPowers_apply_intCast]
  simp

/-- **Tensor coherence**: `τ_{ζ,i}(r) * τ_{ζ,j}(s) = τ_{ζ,i+j}(r * s)`, for all integers `i`,
`j`. -/
@[simp]
theorem mul_tateTwistTrivialization (r s : ZMod n) :
    mul (ZMod n) (KummerCoeff K n) i j (tateTwistTrivialization hζ i r)
      (tateTwistTrivialization hζ j s) = tateTwistTrivialization hζ (i + j) (r * s) :=
  mul_trivialization _ r s

/-- **Tensor coherence as an equality of maps**: under `ℤ/n(i) ⊗ ℤ/n(j) ≃ ℤ/n(i + j)`, the tensor
product `τ_{ζ,i} ⊗ τ_{ζ,j}` is `τ_{ζ,i+j}`, for all integers `i`, `j`. -/
theorem congr_tateTwistTrivialization_trans_mulEquiv (i j : ℤ) :
    TensorProduct.congr (tateTwistTrivialization hζ i) (tateTwistTrivialization hζ j) ≪≫ₗ
        mulEquiv (ZMod n) (KummerCoeff K n) i j =
      TensorProduct.lid (ZMod n) (ZMod n) ≪≫ₗ tateTwistTrivialization hζ (i + j) :=
  congr_trivialization_trans_mulEquiv _ i j

/-- **The bases in opposite weights are dual**: the pairing `ℤ/n(-j) × ℤ/n(j) → ℤ/n` sends
`(τ_{ζ,-j}(r), τ_{ζ,j}(s))` to `r * s`. In particular `τ_{ζ,-1}(1)` takes the value `1` on
`τ_{ζ,1}(1) = ζ`. -/
@[simp]
theorem dualEquiv_tateTwistTrivialization [NeZero (n : K)] (r s : ZMod n) :
    dualEquiv (ZMod n) (KummerCoeff K n) j (tateTwistTrivialization hζ (-j) r)
      (tateTwistTrivialization hζ j s) = r * s :=
  dualEquiv_trivialization _ r s

/-- **In a natural weight `h`, `τ_{ζ,h}` sends `1` to the tensor power `ζ ⊗ ⋯ ⊗ ζ`.** -/
theorem tateTwistTrivialization_natCast_one [NeZero (n : K)] (h : ℕ) :
    tateTwistTrivialization hζ h 1 = tensorPowerEquiv (ZMod n) (KummerCoeff K n) h
      (PiTensorProduct.tprod (ZMod n) fun _ ↦ kummerCoeffTrivialization hζ 1) :=
  trivialization_natCast_one _

/-- **In a negative weight `-h`, `τ_{ζ,-h}` sends `1` to the tensor power `ζ^∨ ⊗ ⋯ ⊗ ζ^∨`** of the
dual basis vector `ζ^∨ : μₙ → ℤ/n`, `ζ ^ i ↦ i`. -/
theorem tateTwistTrivialization_neg_natCast_one [NeZero (n : K)] (h : ℕ) :
    tateTwistTrivialization hζ (-h) 1 = dualTensorPowerEquiv (ZMod n) (KummerCoeff K n) h
      (PiTensorProduct.tprod (ZMod n) fun _ ↦ (kummerCoeffTrivialization hζ).symm.toLinearMap) :=
  trivialization_neg_natCast_one _

/-! ### Changing the root -/

section RootChange

variable {k : ℕ} (hζk : IsPrimitiveRoot (ζ ^ k) n) {u : (ZMod n)ˣ} (hu : (k : ZMod n) = u)

include hu

/-- The trivialization of `μₙ` attached to `ζ ^ u` is `u` times the one attached to `ζ`. -/
theorem kummerCoeffTrivialization_pow :
    kummerCoeffTrivialization hζk = u • kummerCoeffTrivialization hζ := by
  ext1 x
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  have h : (k : ZMod n) • kummerCoeffTrivialization hζ (m : ZMod n) =
      kummerCoeffTrivialization hζ ((k * m : ℤ) : ZMod n) := by
    rw [← map_smul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [LinearEquiv.smul_apply, ← hu, h]
  refine KummerCoeff.ext ?_
  rw [coe_toMul_kummerCoeffTrivialization_intCast, coe_toMul_kummerCoeffTrivialization_intCast,
    map_pow, zpow_mul, zpow_natCast]

/-- **The root-change formula** `τ_{ζ^u,j} = τ_{ζ,j} ∘ (u ^ j ·)`, for a unit `u` of `ℤ/n`
represented by `k` and every integer `j`. -/
theorem tateTwistTrivialization_pow_apply (j : ℤ) (r : ZMod n) :
    tateTwistTrivialization hζk j r =
      tateTwistTrivialization hζ j (((u ^ j : (ZMod n)ˣ) : ZMod n) * r) := by
  rw [tateTwistTrivialization_def, kummerCoeffTrivialization_pow hζ hζk hu, trivialization_smul,
    LinearEquiv.smul_apply, ← map_smul, smul_eq_mul, tateTwistTrivialization_def]

/-- **The root-change formula for the coordinate**: the coordinate of an element of `ℤ/n(j)` with
respect to `ζ ^ u` is `u ^ (-j)` times its coordinate with respect to `ζ`. In weight two the factor
is `u ^ (-2)`. -/
theorem tateTwistTrivialization_pow_symm_apply (x : FiniteTateTwist K n j) :
    (tateTwistTrivialization hζk j).symm x =
      ((u ^ (-j) : (ZMod n)ˣ) : ZMod n) * (tateTwistTrivialization hζ j).symm x := by
  rw [LinearEquiv.symm_apply_eq, tateTwistTrivialization_pow_apply hζ hζk hu, zpow_neg,
    Units.mul_inv_cancel_left, LinearEquiv.apply_symm_apply]

end RootChange

/-- **All finite Tate twists are isomorphic Galois modules when `K` contains a primitive root
`ζ`**: the isomorphism `ℤ/n(i) ≅ ℤ/n(j)` sends the basis vector `ζ^{⊗i}` to `ζ^{⊗j}`. -/
def tateTwistIso (i j : ℤ) :
    ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (FiniteTateTwist K n i) ≅
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) :=
  ofDiscreteModuleIso
    ((tateTwistTrivialization hζ i).symm ≪≫ₗ
      tateTwistTrivialization hζ j).toAddEquiv.toIntLinearEquiv
    fun g x ↦ by rw [smul_finiteTateTwist_eq_self hζ, smul_finiteTateTwist_eq_self hζ]

@[simp]
theorem tateTwistIso_hom_apply (x : FiniteTateTwist K n i) :
    (tateTwistIso hζ i j).hom x =
      tateTwistTrivialization hζ j ((tateTwistTrivialization hζ i).symm x) := by
  rw [tateTwistIso, ofDiscreteModuleIso_hom]
  exact ofDiscreteModuleMap_hom_apply _ _ x

@[simp]
theorem tateTwistIso_inv (i j : ℤ) : (tateTwistIso hζ i j).inv = (tateTwistIso hζ j i).hom := by
  rw [tateTwistIso, tateTwistIso, ofDiscreteModuleIso_inv, ofDiscreteModuleIso_hom]
  -- both sides are the coefficient map of the function `τ_{ζ,i} ∘ τ_{ζ,j}⁻¹`
  rfl

end PrimitiveRoot

/-! ### Comparison with the coefficients of the Galois symbol -/

section TensorPower

open DiagonalTensorPower

variable [NeZero (n : K)] {h : ℕ}

variable (K n h) in
/-- The Galois-equivariant map `μₙ^{⊗h} → ℤ/n(h)` from the tensor power over `ℤ`, which is the
coefficient module of the Galois symbol in degree `h`: a pure tensor over `ℤ` goes to the same pure
tensor over `ℤ/n`. In degree `0` this is the reduction `ℤ → ℤ/n`; for `h ≠ 0` it is bijective
(`TauCeti.tensorPowerTateTwistEquiv`). -/
def tensorPowerToTateTwist :
    DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h →+ FiniteTateTwist K n h :=
  ((tensorPowerEquiv (ZMod n) (KummerCoeff K n) h).toLinearMap.toAddMonoidHom.comp
    (PiTensorProduct.lift ((PiTensorProduct.tprod (ZMod n)).restrictScalars ℤ)).toAddMonoidHom).comp
      (DiagonalTensorPower.equiv _ _ h).symm.toAddMonoidHom

theorem tensorPowerToTateTwist_tprod (x : Fin h → KummerCoeff K n) :
    tensorPowerToTateTwist K n h (DiagonalTensorPower.tprod x) =
      tensorPowerEquiv (ZMod n) (KummerCoeff K n) h (PiTensorProduct.tprod (ZMod n) x) := by
  simp [tensorPowerToTateTwist]

/-- The coordinate of `x₀ ⊗ ⋯ ⊗ x_{h-1}` in a trivialization `e` of `μₙ` is `∏ i, e⁻¹ xᵢ`. -/
@[simp]
theorem val_tensorPowerToTateTwist_tprod (x : Fin h → KummerCoeff K n)
    (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :
    (tensorPowerToTateTwist K n h (DiagonalTensorPower.tprod x)).val e = ∏ i, e.symm (x i) := by
  rw [tensorPowerToTateTwist_tprod, tensorPowerEquiv_tprod]

/-- The map `μₙ^{⊗h} → ℤ/n(h)` is equivariant. -/
@[simp]
theorem tensorPowerToTateTwist_smul (g : AbsoluteGaloisGroup K)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) :
    tensorPowerToTateTwist K n h (g • t) = g • tensorPowerToTateTwist K n h t := by
  have H : (tensorPowerToTateTwist K n h).comp (DistribSMul.toAddMonoidHom _ g) =
      (DistribSMul.toAddMonoidHom _ g).comp (tensorPowerToTateTwist K n h) := by
    ext x : 1
    refine Subtype.ext (funext fun e ↦ ?_)
    simp [FiniteTateTwist.val_smul_apply]
  exact DFunLike.congr_fun H t

/-- The map `μₙ^{⊗h} → ℤ/n(h)` carries the concatenation of tensors to the multiplication of
`ℤ/n(h)` and `ℤ/n(k)`, read in every trivialization `e` of `μₙ`. -/
theorem val_tensorPowerToTateTwist_mulPairing {k : ℕ}
    (s : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) k)
    (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :
    (tensorPowerToTateTwist K n (h + k) (mulPairing _ _ h k s t)).val e =
      (tensorPowerToTateTwist K n h s).val e * (tensorPowerToTateTwist K n k t).val e := by
  let φ (m : ℕ) : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) m →+ ZMod n :=
    (trivialization e m).symm.toAddMonoidHom.comp (tensorPowerToTateTwist K n m)
  have hφ (m : ℕ) (t) : φ m t = (tensorPowerToTateTwist K n m t).val e :=
    trivialization_symm_apply _ _
  have H : (mulPairing _ _ h k).compr₂ (φ (h + k)) =
      (AddMonoidHom.mul.compl₂ (φ k)).comp (φ h) := by
    ext x y
    simp only [AddMonoidHom.compr₂_apply, mulPairing_tprod_tprod, AddMonoidHom.comp_apply,
      AddMonoidHom.compl₂_apply, AddMonoidHom.mul_apply, hφ]
    rw [val_tensorPowerToTateTwist_tprod, val_tensorPowerToTateTwist_tprod,
      val_tensorPowerToTateTwist_tprod, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  simpa [hφ] using DFunLike.congr_fun (DFunLike.congr_fun H s) t

/-- For `h ≠ 0`, the map `μₙ^{⊗h} → ℤ/n(h)` is bijective: both sides are cyclic of order `n`,
generated by the tensor power of a generator of `μₙ`. -/
theorem tensorPowerToTateTwist_bijective (hh : h ≠ 0) :
    Function.Bijective (tensorPowerToTateTwist K n h) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n))
  let t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h := tprod fun _ ↦ e 1
  have ht (c : Fin h → ℤ) : tprod (fun i ↦ c i • e 1) = (∏ i, c i) • t := by
    rw [← equiv_tprod, MultilinearMap.map_smul_univ, map_zsmul, equiv_tprod]
    simp only [RingHom.id_apply, t]
  -- the generator `t` is killed by `n`, as one of its factors is
  have hn : n • t = 0 := by
    have : NeZero h := ⟨hh⟩
    have hc := ht (Pi.mulSingle 0 (n : ℤ))
    rw [Fintype.prod_pi_mulSingle' 0 (n : ℤ), natCast_zsmul] at hc
    rw [← hc, ← equiv_tprod, MultilinearMap.map_coord_zero _ 0, map_zero]
    rw [Pi.mulSingle_eq_same, natCast_zsmul, ← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  let ψ : ZMod n →+ DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h :=
    ZMod.lift n ⟨zmultiplesHom _ t, by simpa using hn⟩
  have hψ (m : ℤ) : ψ m = m • t := by simp [ψ]
  refine ⟨?_, fun y ↦ ?_⟩
  · have H : (ψ.comp (trivialization e h).symm.toAddMonoidHom).comp (tensorPowerToTateTwist K n h) =
        AddMonoidHom.id _ := by
      ext x
      choose c hc using fun i ↦ ZMod.intCast_surjective (e.symm (x i))
      have hx : x = fun i ↦ c i • e 1 := funext fun i ↦ by
        rw [← map_zsmul, zsmul_one, hc, LinearEquiv.apply_symm_apply]
      have hv : (tensorPowerToTateTwist K n h (tprod x)).val e = ((∏ i, c i : ℤ) : ZMod n) := by
        rw [val_tensorPowerToTateTwist_tprod, Int.cast_prod, Finset.prod_congr rfl fun i _ ↦ hc i]
      calc ψ ((trivialization e h).symm (tensorPowerToTateTwist K n h (tprod x)))
          = (∏ i, c i) • t := by rw [trivialization_symm_apply, hv, hψ]
        _ = tprod x := by rw [← ht, ← hx]
    exact (show Function.LeftInverse (ψ.comp (trivialization e h).symm.toAddMonoidHom) _ from
      DFunLike.congr_fun H).injective
  · obtain ⟨m, hm⟩ := ZMod.intCast_surjective (y.val e)
    refine ⟨m • t, ext_of_apply_eq e ?_⟩
    rw [map_zsmul, ← trivialization_symm_apply, map_zsmul, trivialization_symm_apply, ← hm]
    simp [t]

variable (K n) in
/-- **`μₙ^{⊗h} = ℤ/n(h)` for `h ≥ 1`**: the coefficient module of the Galois symbol in degree `h`,
a tensor power over `ℤ`, is the finite Tate twist of weight `h`, a tensor power over `ℤ/n`. -/
def tensorPowerTateTwistEquiv (hh : h ≠ 0) :
    DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h ≃+ FiniteTateTwist K n h :=
  .ofBijective (tensorPowerToTateTwist K n h) (tensorPowerToTateTwist_bijective hh)

@[simp]
theorem tensorPowerTateTwistEquiv_apply (hh : h ≠ 0)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) :
    tensorPowerTateTwistEquiv K n hh t = tensorPowerToTateTwist K n h t :=
  (rfl)

end TensorPower

end TauCeti
