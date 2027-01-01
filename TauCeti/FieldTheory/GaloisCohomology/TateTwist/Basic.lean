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
public import TauCeti.LinearAlgebra.PiTensorProduct.ChangeScalars
public import TauCeti.LinearAlgebra.TensorPower.ZPow.TensorPower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.TensorPower
import TauCeti.Algebra.Module.ZMod.Val
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The finite Tate twists `ℤ/n(j)` of a field and their primitive-root bases

For a field `K`, a natural number `n` invertible in `K` and an integer `j`, the
**finite Tate twist** `ℤ/n(j) = μₙ^{⊗j}` is `TauCeti.FiniteTateTwist K n j`, the integer tensor
power over `ℤ/n` (`TauCeti.tensorZPow`) of the `n`-th roots of unity `μₙ = KummerCoeff K n` of a
separable closure of `K`. It is a discrete module over the absolute Galois group `G_K`, which acts
through the `j`-th power of the cyclotomic character modulo `n`, and it comes with the canonical
identifications `ℤ/n(0) = ℤ/n`, `ℤ/n(1) = μₙ`, `ℤ/n(i) ⊗ ℤ/n(j) = ℤ/n(i + j)` and
`ℤ/n(-j) = ℤ/n(j)^∨`, all of them equivariant.

The definition makes sense for every `n`, but if `n` is zero in `K`, then `μₙ` is not free of rank
one over `ℤ/n`, and `FiniteTateTwist K n j` is the zero module in every weight. The multiplication
and the duality still hold in that case; the identifications in the weights `0` and `1`, the
description of the action by the cyclotomic character and the comparison with `μₙ^{⊗h}` need `n` to
be invertible in `K`.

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
* `TauCeti.FiniteTateTwist.toKummerCoeff`: the equivariant map `ℤ/n(1) → μₙ`.
* `IsPrimitiveRoot.tateTwistTrivialization`: the primitive-root trivialization
  `τ_{ζ,j} : ℤ/n ≃ ℤ/n(j)`, induced by the trivialization
  `IsPrimitiveRoot.kummerCoeffTrivialization` of `μₙ`.
* `IsPrimitiveRoot.tateTwistIso`: the isomorphism of Galois modules `ℤ/n(i) ≅ ℤ/n(j)` selected by
  `ζ`.
* `TauCeti.tensorPowerToTateTwist`, `TauCeti.tensorPowerTateTwistEquiv`: the comparison of `ℤ/n(h)`
  with the coefficient module `μₙ^{⊗h}` of the Galois symbol, a tensor power over `ℤ`, for `n`
  invertible in `K`. Both directions send a pure tensor to the same pure tensor.

## Main results

* `TauCeti.FiniteTateTwist.natCard_eq`: `ℤ/n(j)` has `n` elements, for `n` invertible in `K`.
* `TauCeti.FiniteTateTwist.apply_val_smul`: in a trivialization of `μₙ`, an automorphism `g` acts on
  `ℤ/n(j)` as `g ^ j` acts on `μₙ`.
* `TauCeti.FiniteTateTwist.smul_eq_modularCyclotomicCharacter_zpow_smul`: the Galois action on
  `ℤ/n(j)` is the `j`-th power of the cyclotomic character, for `n` invertible in `K`.
* `IsPrimitiveRoot.smul_finiteTateTwist_eq_self`: the action is trivial when `ζ ∈ K`.
* `IsPrimitiveRoot.tateTwistTrivialization_zero`, `IsPrimitiveRoot.tateTwistTrivialization_one`,
  `IsPrimitiveRoot.tateTwistTrivialization_natCast_apply_one`,
  `IsPrimitiveRoot.tateTwistTrivialization_neg_natCast_apply_one`: the values of `τ_{ζ,j}`.
* `IsPrimitiveRoot.tensorProductCongr_tateTwistTrivialization_trans_mulEquiv`:
  `τ_{ζ,i} ⊗ τ_{ζ,j} = τ_{ζ,i+j}`.
* `IsPrimitiveRoot.dualEquiv_tateTwistTrivialization`: the bases in weights `-j` and `j` are dual.
* `IsPrimitiveRoot.tateTwistTrivialization_pow_apply`,
  `IsPrimitiveRoot.tateTwistTrivialization_pow_symm_apply`: the root-change formulas.
* `TauCeti.tensorPowerToTateTwist_bijective`: `μₙ^{⊗h} = ℤ/n(h)` for `h ≥ 1` and `n`
  invertible in `K`.
* `TauCeti.nonempty_zmod_addEquiv_diagonalTensorPower_kummerCoeff`,
  `TauCeti.natCard_diagonalTensorPower_kummerCoeff`: `μₙ^{⊗h}` is cyclic of order `n` for `h ≥ 1`
  and `n` invertible in `K`.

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
tensor power over `ℤ/n` of the `n`-th roots of unity of a separable closure of `K`.

This is the intended object when `n` is invertible in `K`. If `n` is zero in `K`, then `μₙ` is not
free of rank one over `ℤ/n` (`TauCeti.isEmpty_zmodLinearEquiv_kummerCoeff`), and this is the zero
module for every `j`. -/
abbrev FiniteTateTwist (j : ℤ) : Type _ := tensorZPow (ZMod n) (KummerCoeff K n) j

variable {K n} {i j : ℤ}

namespace FiniteTateTwist

/-! ### The underlying group -/

/-- **`ℤ/n(j)` is a cyclic group**, for every `n` and `j`. -/
instance : IsAddCyclic (FiniteTateTwist K n j) := by
  cases isEmpty_or_nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) with
  | inl h => exact inferInstance
  | inr h =>
    obtain ⟨e⟩ := h
    exact isAddCyclic_of_surjective (trivialization e j) (trivialization e j).surjective

variable (K n j) in
/-- **`ℤ/n(j)` has `n` elements** for `n` invertible in `K`. -/
theorem natCard_eq [NeZero (n : K)] : Nat.card (FiniteTateTwist K n j) = n := by
  obtain ⟨e⟩ := nonempty_zmodLinearEquiv_kummerCoeff (K := K) (n := n)
  rw [← Nat.card_congr (trivialization e j).toEquiv, Nat.card_zmod]

/-! ### The Galois action -/

/-- **The Galois action on `ℤ/n(j)`** is induced by the action on `μₙ`. -/
instance : DistribMulAction (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) :=
  DistribMulAction.compHom _ ((congrAut (ZMod n) (KummerCoeff K n) j).comp
    (DistribMulAction.toModuleAut (ZMod n) (KummerCoeff K n)))

theorem smul_def (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j) :
    g • x = tensorZPow.congr j (DistribMulAction.toLinearEquiv (ZMod n) (KummerCoeff K n) g) x :=
  -- the action is `DistribMulAction.compHom` along `congrAut`
  DFunLike.congr_fun (congrAut_apply _) x

/-- The coordinate of `g • x` in the trivialization `e` of `μₙ` is the coordinate of `x` in the
trivialization `g⁻¹ ∘ e`. -/
@[simp]
theorem val_smul_apply (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j)
    (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :
    (g • x).val e = x.val (e.trans (DistribMulAction.toLinearEquiv _ _ g).symm) := by
  rw [smul_def, val_congr_apply]

/-- If `g` acts on `μₙ` as multiplication by the unit `u` of `ℤ/n`, then it acts on `ℤ/n(j)` as
multiplication by `u ^ j`. -/
theorem smul_eq_zpow_smul {g : AbsoluteGaloisGroup K} {u : (ZMod n)ˣ}
    (h : ∀ x : KummerCoeff K n, g • x = u • x) (x : FiniteTateTwist K n j) :
    g • x = u ^ j • x :=
  (smul_def g x).trans (congr_eq_zpow_smul h x)

/-- **In a trivialization `e` of `μₙ`, an automorphism `g` acts on `ℤ/n(j)` as `g ^ j` acts on
`μₙ`**: if `x` has coordinate `r`, the coordinate `r'` of `g • x` satisfies `e r' = g ^ j • e r`. -/
theorem apply_val_smul (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n j) : e ((g • x).val e) = g ^ j • e (x.val e) := by
  have hg : DistribMulAction.toLinearEquiv (ZMod n) (KummerCoeff K n) g ^ j =
      DistribMulAction.toLinearEquiv (ZMod n) (KummerCoeff K n) (g ^ j) :=
    (map_zpow (DistribMulAction.toModuleAut (ZMod n) (KummerCoeff K n)) g j).symm
  rw [smul_def, apply_val_congr_apply, hg, DistribMulAction.toLinearEquiv_apply]

/-- **`ℤ/n(j)` is a discrete Galois module**: the action of `G_K` is continuous for the discrete
topology, for every `n` and `j`. -/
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
      -- an automorphism fixing the generator `e 1` of `μₙ` acts trivially on `ℤ/n(j)`
      refine Subgroup.isOpen_mono (fun g hg ↦ ?_)
        (stabilizer_isOpen (AbsoluteGaloisGroup K) (e 1))
      have h1 (y : KummerCoeff K n) : g • y = (1 : (ZMod n)ˣ) • y := by
        have hy : e.symm y • e 1 = y := by simpa using e.symm.apply_smul_symm_one y
        rw [one_smul, ← hy, smul_comm, MulAction.mem_stabilizer_iff.1 hg]
      rw [MulAction.mem_stabilizer_iff, smul_eq_zpow_smul h1, one_zpow, one_smul]

/-- **`G_K` acts on `ℤ/n(j)` through the `j`-th power of the cyclotomic character** modulo `n`, for
`n` invertible in `K`. -/
theorem smul_eq_modularCyclotomicCharacter_zpow_smul [NeZero (n : K)]
    (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j) :
    haveI : NeZero n := .of_neZero_natCast K
    g • x = modularCyclotomicCharacter (SeparableClosure K)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n)
        g.toRingEquiv ^ j • x := by
  have : NeZero n := .of_neZero_natCast K
  refine smul_eq_zpow_smul (fun y ↦ KummerCoeff.ext ?_) x
  have h := modularCyclotomicCharacter.spec (SeparableClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) g.toRingEquiv
    y.toMul.property
  rw [Units.smul_def, ZMod.smul_eq_val_nsmul]
  simpa using h

/-- `G_K` acts trivially on `ℤ/n(0)`. -/
@[simp]
theorem smul_eq_self_of_weight_zero (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n 0) :
    g • x = x := by
  rw [smul_def, congr_eq_det_zpow_smul, zpow_zero, one_smul]

/-- The identification `μₙ = ℤ/n(1)` is equivariant. -/
@[simp]
theorem oneEquiv_smul [NeZero (n : K)] (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n) :
    oneEquiv (ZMod n) (KummerCoeff K n) (g • x) = g • oneEquiv (ZMod n) (KummerCoeff K n) x := by
  rw [smul_def, congr_oneEquiv, DistribMulAction.toLinearEquiv_apply]

/-- The identification `ℤ/n(1) = μₙ` is equivariant. -/
@[simp]
theorem oneEquiv_symm_smul [NeZero (n : K)] (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n 1) :
    (oneEquiv (ZMod n) (KummerCoeff K n)).symm (g • x) =
      g • (oneEquiv (ZMod n) (KummerCoeff K n)).symm x := by
  rw [LinearEquiv.symm_apply_eq, oneEquiv_smul, LinearEquiv.apply_symm_apply]

variable (K n) in
/-- The identification `ℤ/n(1) = μₙ`, as an equivariant homomorphism. -/
def toKummerCoeff [NeZero (n : K)] :
    FiniteTateTwist K n 1 →+[AbsoluteGaloisGroup K] KummerCoeff K n :=
  { (oneEquiv (ZMod n) (KummerCoeff K n)).symm.toAddMonoidHom with
    map_smul' := oneEquiv_symm_smul }

/-- The map `ℤ/n(1) → μₙ` is the inverse of `TauCeti.tensorZPow.oneEquiv`. -/
@[simp]
theorem toKummerCoeff_apply [NeZero (n : K)] (x : FiniteTateTwist K n 1) :
    toKummerCoeff K n x = (oneEquiv (ZMod n) (KummerCoeff K n)).symm x :=
  (rfl)

/-- The equivariant map `ℤ/n(1) → μₙ` is bijective. -/
theorem toKummerCoeff_bijective [NeZero (n : K)] : Function.Bijective (toKummerCoeff K n) :=
  (oneEquiv (ZMod n) (KummerCoeff K n)).symm.bijective

/-- The multiplication `ℤ/n(i) × ℤ/n(j) → ℤ/n(i + j)` is equivariant. -/
@[simp]
theorem mul_smul_smul (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n i)
    (y : FiniteTateTwist K n j) :
    mul (ZMod n) (KummerCoeff K n) i j (g • x) (g • y) =
      g • mul (ZMod n) (KummerCoeff K n) i j x y := by
  rw [smul_def, smul_def, smul_def, congr_mul]

/-- The multiplication `ℤ/n(i) × ℤ/n(j) → ℤ/n(k)`, for `i + j = k`, is equivariant. -/
@[simp]
theorem homEquiv_smul_smul {k : ℤ} (h : i + j = k) (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n i) (y : FiniteTateTwist K n j) :
    homEquiv h (g • x) (g • y) = g • homEquiv h x y := by
  rw [smul_def, smul_def, smul_def, congr_homEquiv_apply]

/-- The pairing `ℤ/n(-j) × ℤ/n(j) → ℤ/n` is Galois invariant. -/
@[simp]
theorem dualEquiv_smul_smul (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n (-j))
    (y : FiniteTateTwist K n j) :
    dualEquiv (ZMod n) (KummerCoeff K n) j (g • x) (g • y) =
      dualEquiv (ZMod n) (KummerCoeff K n) j x y := by
  rw [smul_def, smul_def, dualEquiv_congr_congr]

end FiniteTateTwist

/-- **`G_K` acts trivially on `ℤ/n(j)`** when `K` contains a primitive `n`-th root of unity. -/
theorem _root_.IsPrimitiveRoot.smul_finiteTateTwist_eq_self {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (g : AbsoluteGaloisGroup K) (x : FiniteTateTwist K n j) : g • x = x := by
  obtain rfl | hn := eq_or_ne n 0
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    rw [FiniteTateTwist.smul_eq_zpow_smul (u := 1) (fun y ↦ by
      rw [one_smul, smul_kummerCoeff_eq_self hζ]) x, one_zpow, one_smul]

/-! ### The basis of a primitive root of unity -/

section PrimitiveRoot

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- **The primitive-root trivialization** `τ_{ζ,j} : ℤ/n ≃ ℤ/n(j)` of a primitive `n`-th root of
unity `ζ ∈ K`, for every integer `j`. It sends `1` to the basis vector `ζ^{⊗j}`. -/
def _root_.IsPrimitiveRoot.tateTwistTrivialization (j : ℤ) :
    ZMod n ≃ₗ[ZMod n] FiniteTateTwist K n j :=
  trivialization hζ.kummerCoeffTrivialization j

theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_def (j : ℤ) :
    hζ.tateTwistTrivialization j = trivialization hζ.kummerCoeffTrivialization j :=
  (rfl)

/-- The coordinate `τ_{ζ,j}⁻¹(x)` of `x ∈ ℤ/n(j)` with respect to `ζ` is its coordinate in the
trivialization of `μₙ` by `ζ`. -/
-- Not `@[simp]`: `LinearEquiv.symm_apply_apply` and `LinearEquiv.apply_symm_apply` should apply to
-- `(hζ.tateTwistTrivialization j).symm`.
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_symm_apply (x : FiniteTateTwist K n j) :
    (hζ.tateTwistTrivialization j).symm x = x.val hζ.kummerCoeffTrivialization :=
  trivialization_symm_apply _ x

/-- The coordinate of `τ_{ζ,j}(r)` in the trivialization of `μₙ` by `ζ` is `r`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.val_tateTwistTrivialization_apply_self (r : ZMod n) :
    (hζ.tateTwistTrivialization j r).val hζ.kummerCoeffTrivialization = r :=
  val_trivialization_apply_self _ r

/-- **The weight-zero formula**: `τ_{ζ,0}` is the canonical identification `ℤ/n = ℤ/n(0)`, for
every primitive root `ζ`. -/
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_zero :
    haveI := hζ.neZero'
    hζ.tateTwistTrivialization 0 = zeroEquiv (ZMod n) (KummerCoeff K n) :=
  haveI := hζ.neZero'
  trivialization_zero _

/-- **The weight-one formula**: under `μₙ = ℤ/n(1)`, the map `τ_{ζ,1}` is `i ↦ ζ ^ i`. -/
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_one :
    haveI := hζ.neZero'
    hζ.tateTwistTrivialization 1 =
      hζ.kummerCoeffTrivialization.trans (oneEquiv (ZMod n) (KummerCoeff K n)) :=
  haveI := hζ.neZero'
  trivialization_one _

/-- **The weight-one formula through Mathlib's primitive-root maps**: `τ_{ζ,1}` is
`IsPrimitiveRoot.zmodEquivZPowers`, the identification of `ℤ/n` with the powers of `ζ` in `Kˣ`,
followed by the embedding of `K` in its separable closure. -/
theorem _root_.IsPrimitiveRoot.coe_toMul_oneEquiv_symm_tateTwistTrivialization_one (x : ZMod n) :
    haveI := hζ.neZero'
    (((oneEquiv (ZMod n) (KummerCoeff K n)).symm (hζ.tateTwistTrivialization 1 x)).toMul :
      (SeparableClosure K)ˣ) = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom
        (((hζ.isUnit_unit (NeZero.ne n)).zmodEquivZPowers x).toMul : Kˣ) := by
  have := hζ.neZero'
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  refine Units.ext ?_
  rw [hζ.tateTwistTrivialization_one, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    hζ.coe_toMul_kummerCoeffTrivialization_intCast, IsPrimitiveRoot.zmodEquivZPowers_apply_intCast]
  simp

/-- **Tensor coherence**: `τ_{ζ,i}(r) * τ_{ζ,j}(s) = τ_{ζ,i+j}(r * s)`, for all integers `i`,
`j`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.mul_tateTwistTrivialization (r s : ZMod n) :
    mul (ZMod n) (KummerCoeff K n) i j (hζ.tateTwistTrivialization i r)
      (hζ.tateTwistTrivialization j s) = hζ.tateTwistTrivialization (i + j) (r * s) :=
  mul_trivialization _ r s

/-- **Tensor coherence for the linear maps between the twists**: for `i + j = k`, the linear map
`ℤ/n(j) → ℤ/n(k)` attached to `τ_{ζ,i}(r)` sends `τ_{ζ,j}(s)` to `τ_{ζ,k}(r * s)`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.homEquiv_tateTwistTrivialization {k : ℤ} (h : i + j = k)
    (r s : ZMod n) :
    homEquiv h (hζ.tateTwistTrivialization i r) (hζ.tateTwistTrivialization j s) =
      hζ.tateTwistTrivialization k (r * s) :=
  homEquiv_trivialization h _ r s

/-- **Tensor coherence as an equality of maps**: under `ℤ/n(i) ⊗ ℤ/n(j) ≃ ℤ/n(i + j)`, the tensor
product `τ_{ζ,i} ⊗ τ_{ζ,j}` is `τ_{ζ,i+j}`, for all integers `i`, `j`. -/
theorem _root_.IsPrimitiveRoot.tensorProductCongr_tateTwistTrivialization_trans_mulEquiv (i j : ℤ) :
    TensorProduct.congr (hζ.tateTwistTrivialization i) (hζ.tateTwistTrivialization j) ≪≫ₗ
        mulEquiv (ZMod n) (KummerCoeff K n) i j =
      TensorProduct.lid (ZMod n) (ZMod n) ≪≫ₗ hζ.tateTwistTrivialization (i + j) :=
  tensorProductCongr_trivialization_trans_mulEquiv _ i j

/-- **The bases in opposite weights are dual**: the pairing `ℤ/n(-j) × ℤ/n(j) → ℤ/n` sends
`(τ_{ζ,-j}(r), τ_{ζ,j}(s))` to `r * s`. In particular `τ_{ζ,-1}(1)` takes the value `1` on
`τ_{ζ,1}(1) = ζ`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.dualEquiv_tateTwistTrivialization (r s : ZMod n) :
    dualEquiv (ZMod n) (KummerCoeff K n) j (hζ.tateTwistTrivialization (-j) r)
      (hζ.tateTwistTrivialization j s) = r * s :=
  dualEquiv_trivialization _ r s

/-- **In a natural weight `h`, `τ_{ζ,h}` sends `1` to the tensor power `ζ ⊗ ⋯ ⊗ ζ`.** -/
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_natCast_apply_one (h : ℕ) :
    haveI := hζ.neZero'
    hζ.tateTwistTrivialization h 1 = tensorPowerEquiv (ZMod n) (KummerCoeff K n) h
      (PiTensorProduct.tprod (ZMod n) fun _ ↦ hζ.kummerCoeffTrivialization 1) :=
  haveI := hζ.neZero'
  trivialization_natCast_apply_one _

/-- **In a negative weight `-h`, `τ_{ζ,-h}` sends `1` to the tensor power `ζ^∨ ⊗ ⋯ ⊗ ζ^∨`** of the
dual basis vector `ζ^∨ : μₙ → ℤ/n`, `ζ ^ i ↦ i`. -/
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_neg_natCast_apply_one (h : ℕ) :
    haveI := hζ.neZero'
    hζ.tateTwistTrivialization (-h) 1 = dualTensorPowerEquiv (ZMod n) (KummerCoeff K n) h
      (PiTensorProduct.tprod (ZMod n) fun _ ↦ hζ.kummerCoeffTrivialization.symm.toLinearMap) :=
  haveI := hζ.neZero'
  trivialization_neg_natCast_apply_one _

/-! ### Changing the root -/

section RootChange

variable {k : ℕ} (hζk : IsPrimitiveRoot (ζ ^ k) n) {u : (ZMod n)ˣ} (hu : (k : ZMod n) = u)

include hu

/-- **The root-change formula** `τ_{ζ^u,j} = τ_{ζ,j} ∘ (u ^ j ·)`, for a unit `u` of `ℤ/n`
represented by `k` and every integer `j`. -/
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_pow_apply (j : ℤ) (r : ZMod n) :
    hζk.tateTwistTrivialization j r =
      hζ.tateTwistTrivialization j (((u ^ j : (ZMod n)ˣ) : ZMod n) * r) := by
  rw [hζk.tateTwistTrivialization_def, hζ.kummerCoeffTrivialization_pow hζk hu, trivialization_smul,
    LinearEquiv.smul_apply, ← map_smul, smul_eq_mul, hζ.tateTwistTrivialization_def]

/-- **The root-change formula for the coordinate**: the coordinate of an element of `ℤ/n(j)` with
respect to `ζ ^ u` is `u ^ (-j)` times its coordinate with respect to `ζ`. In weight two the factor
is `u ^ (-2)`. -/
theorem _root_.IsPrimitiveRoot.tateTwistTrivialization_pow_symm_apply (x : FiniteTateTwist K n j) :
    (hζk.tateTwistTrivialization j).symm x =
      ((u ^ (-j) : (ZMod n)ˣ) : ZMod n) * (hζ.tateTwistTrivialization j).symm x := by
  rw [LinearEquiv.symm_apply_eq, hζ.tateTwistTrivialization_pow_apply hζk hu, zpow_neg,
    Units.mul_inv_cancel_left, LinearEquiv.apply_symm_apply]

end RootChange

/-- **All finite Tate twists are isomorphic Galois modules when `K` contains a primitive root
`ζ`**: the `ℤ/n`-linear isomorphism `ℤ/n(i) ≅ ℤ/n(j)` sends the basis vector `ζ^{⊗i}` to
`ζ^{⊗j}`. -/
def _root_.IsPrimitiveRoot.tateTwistIso (i j : ℤ) :
    ofDiscreteModule (ZMod n) (AbsoluteGaloisGroup K) (FiniteTateTwist K n i) ≅
      ofDiscreteModule (ZMod n) (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) :=
  ofDiscreteModuleIso ((hζ.tateTwistTrivialization i).symm ≪≫ₗ hζ.tateTwistTrivialization j)
    fun g x ↦ by rw [hζ.smul_finiteTateTwist_eq_self, hζ.smul_finiteTateTwist_eq_self]

@[simp]
theorem _root_.IsPrimitiveRoot.tateTwistIso_hom_apply (x : FiniteTateTwist K n i) :
    (hζ.tateTwistIso i j).hom x =
      hζ.tateTwistTrivialization j ((hζ.tateTwistTrivialization i).symm x) := by
  rw [IsPrimitiveRoot.tateTwistIso, ofDiscreteModuleIso_hom]
  exact ofDiscreteModuleMap_hom_apply _ _ x

@[simp]
theorem _root_.IsPrimitiveRoot.tateTwistIso_inv (i j : ℤ) :
    (hζ.tateTwistIso i j).inv = (hζ.tateTwistIso j i).hom := by
  simp only [IsPrimitiveRoot.tateTwistIso, ofDiscreteModuleIso_inv, ofDiscreteModuleIso_hom,
    LinearEquiv.trans_symm, LinearEquiv.symm_symm]

end PrimitiveRoot

/-! ### Comparison with the coefficients of the Galois symbol -/

section TensorPower

open DiagonalTensorPower
open scoped TensorProduct

variable [NeZero (n : K)] {h : ℕ}

variable (K n h) in
/-- The Galois-equivariant map `μₙ^{⊗h} → ℤ/n(h)` from the tensor power over `ℤ`, which is the
coefficient module of the Galois symbol in degree `h`: a pure tensor over `ℤ` goes to the same pure
tensor over `ℤ/n`. In degree `0` this is the reduction `ℤ → ℤ/n`; for `h ≠ 0` it is bijective
(`TauCeti.tensorPowerTateTwistEquiv`). -/
def tensorPowerToTateTwist :
    DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h →+ FiniteTateTwist K n h :=
  ((tensorPowerEquiv (ZMod n) (KummerCoeff K n) h).toLinearMap.toAddMonoidHom.comp
    (PiTensorProduct.changeScalars ℤ (ZMod n) fun _ ↦ KummerCoeff K n).toAddMonoidHom).comp
      (DiagonalTensorPower.equiv _ _ h).symm.toAddMonoidHom

/-- The map `μₙ^{⊗h} → ℤ/n(h)` is the change of scalars `PiTensorProduct.changeScalars` from `ℤ` to
`ℤ/n` on the underlying tensor powers. -/
theorem tensorPowerToTateTwist_diagonalTensorPowerEquiv (t : ⨂[ℤ]^h (KummerCoeff K n)) :
    tensorPowerToTateTwist K n h (DiagonalTensorPower.equiv _ _ h t) =
      tensorPowerEquiv (ZMod n) (KummerCoeff K n) h
        (PiTensorProduct.changeScalars ℤ (ZMod n) (fun _ ↦ KummerCoeff K n) t) := by
  simp [tensorPowerToTateTwist]

@[simp]
theorem tensorPowerToTateTwist_tprod (x : Fin h → KummerCoeff K n) :
    tensorPowerToTateTwist K n h (DiagonalTensorPower.tprod x) =
      tensorPowerEquiv (ZMod n) (KummerCoeff K n) h (PiTensorProduct.tprod (ZMod n) x) := by
  simp [tensorPowerToTateTwist]

/-- The coordinate of `x₀ ⊗ ⋯ ⊗ x_{h-1}` in a trivialization `e` of `μₙ` is `∏ i, e⁻¹ xᵢ`. -/
theorem val_tensorPowerToTateTwist_tprod (x : Fin h → KummerCoeff K n)
    (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :
    (tensorPowerToTateTwist K n h (DiagonalTensorPower.tprod x)).val e = ∏ i, e.symm (x i) := by
  rw [tensorPowerToTateTwist_tprod, val_tensorPowerEquiv_tprod]

/-- The map `μₙ^{⊗h} → ℤ/n(h)` is equivariant. -/
@[simp]
theorem tensorPowerToTateTwist_smul (g : AbsoluteGaloisGroup K)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) :
    tensorPowerToTateTwist K n h (g • t) = g • tensorPowerToTateTwist K n h t := by
  have H : (tensorPowerToTateTwist K n h).comp (DistribSMul.toAddMonoidHom _ g) =
      (DistribSMul.toAddMonoidHom _ g).comp (tensorPowerToTateTwist K n h) := by
    ext x : 1
    ext e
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
  obtain ⟨s, rfl⟩ := (DiagonalTensorPower.equiv _ _ h).surjective s
  obtain ⟨t, rfl⟩ := (DiagonalTensorPower.equiv _ _ k).surjective t
  rw [mulPairing_equiv, tensorPowerToTateTwist_diagonalTensorPowerEquiv,
    tensorPowerToTateTwist_diagonalTensorPowerEquiv,
    tensorPowerToTateTwist_diagonalTensorPowerEquiv, TensorPower.changeScalars_mulEquiv,
    val_tensorPowerEquiv_mulEquiv]

variable (K n) in
/-- **`μₙ^{⊗h} = ℤ/n(h)` for `h ≥ 1`** and `n` invertible in `K`: the coefficient module of the
Galois symbol in degree `h`, a tensor power over `ℤ`, is the finite Tate twist of weight `h`, a
tensor power over `ℤ/n`. The tensor powers of a `ℤ/n`-module over `ℤ` and over `ℤ/n` agree by
`PiTensorProduct.changeScalarsEquiv`. -/
def tensorPowerTateTwistEquiv (hh : h ≠ 0) :
    DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h ≃+ FiniteTateTwist K n h :=
  have : NeZero h := ⟨hh⟩
  have := Algebra.isEpi_of_surjective_algebraMap ℤ (ZMod n) (ZMod.ringHom_surjective _)
  -- `AddEquivClass.toAddEquiv` and not `LinearEquiv.toAddEquiv`: the latter looks for a `ℤ`-module
  -- structure on `⨂[ZMod n]^h μₙ` and finds that of an additive group, not that of a tensor product
  (DiagonalTensorPower.equiv _ _ h).symm.trans <|
    (AddEquivClass.toAddEquiv <|
      PiTensorProduct.changeScalarsEquiv ℤ (ZMod n) fun _ ↦ KummerCoeff K n).trans
        (tensorPowerEquiv (ZMod n) (KummerCoeff K n) h).toAddEquiv

@[simp]
theorem tensorPowerTateTwistEquiv_apply (hh : h ≠ 0)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) :
    tensorPowerTateTwistEquiv K n hh t = tensorPowerToTateTwist K n h t := by
  simp [tensorPowerTateTwistEquiv, tensorPowerToTateTwist]

/-- **`μₙ^{⊗h}` is cyclic of order `n`** for `h ≥ 1` and `n` invertible in `K`. The isomorphism with
`ℤ/n` is noncanonical, and not equivariant in general. -/
theorem nonempty_zmod_addEquiv_diagonalTensorPower_kummerCoeff (hh : h ≠ 0) :
    Nonempty (ZMod n ≃+ DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) := by
  obtain ⟨e⟩ := nonempty_zmodLinearEquiv_kummerCoeff (K := K) (n := n)
  exact ⟨(trivialization e h).toAddEquiv.trans (tensorPowerTateTwistEquiv K n hh).symm⟩

/-- `μₙ^{⊗h}` has `n` elements, for `h ≥ 1` and `n` invertible in `K`. -/
theorem natCard_diagonalTensorPower_kummerCoeff (hh : h ≠ 0) :
    Nat.card (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) = n := by
  obtain ⟨e⟩ := nonempty_zmod_addEquiv_diagonalTensorPower_kummerCoeff (K := K) (n := n) hh
  rw [← Nat.card_congr e.toEquiv, Nat.card_zmod]

@[simp]
theorem tensorPowerTateTwistEquiv_symm_tensorPowerToTateTwist (hh : h ≠ 0)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) :
    (tensorPowerTateTwistEquiv K n hh).symm (tensorPowerToTateTwist K n h t) = t := by
  rw [← tensorPowerTateTwistEquiv_apply hh, AddEquiv.symm_apply_apply]

@[simp]
theorem tensorPowerToTateTwist_tensorPowerTateTwistEquiv_symm (hh : h ≠ 0)
    (x : FiniteTateTwist K n h) :
    tensorPowerToTateTwist K n h ((tensorPowerTateTwistEquiv K n hh).symm x) = x := by
  rw [← tensorPowerTateTwistEquiv_apply hh, AddEquiv.apply_symm_apply]

/-- The inverse of `μₙ^{⊗h} = ℤ/n(h)` sends a pure tensor over `ℤ/n` to the same pure tensor over
`ℤ`. -/
@[simp]
theorem tensorPowerTateTwistEquiv_symm_tensorPowerEquiv_tprod (hh : h ≠ 0)
    (x : Fin h → KummerCoeff K n) :
    (tensorPowerTateTwistEquiv K n hh).symm
      (tensorPowerEquiv (ZMod n) (KummerCoeff K n) h (PiTensorProduct.tprod (ZMod n) x)) =
        DiagonalTensorPower.tprod x := by
  rw [AddEquiv.symm_apply_eq, tensorPowerTateTwistEquiv_apply, tensorPowerToTateTwist_tprod]

/-- The inverse of `μₙ^{⊗h} = ℤ/n(h)` is equivariant. -/
@[simp]
theorem tensorPowerTateTwistEquiv_symm_smul (hh : h ≠ 0) (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n h) :
    (tensorPowerTateTwistEquiv K n hh).symm (g • x) =
      g • (tensorPowerTateTwistEquiv K n hh).symm x := by
  rw [AddEquiv.symm_apply_eq, tensorPowerTateTwistEquiv_apply, tensorPowerToTateTwist_smul,
    tensorPowerToTateTwist_tensorPowerTateTwistEquiv_symm]

/-- For `h ≠ 0`, the map `μₙ^{⊗h} → ℤ/n(h)` is bijective. -/
theorem tensorPowerToTateTwist_bijective (hh : h ≠ 0) :
    Function.Bijective (tensorPowerToTateTwist K n h) := by
  simpa only [funext (tensorPowerTateTwistEquiv_apply hh)] using
    (tensorPowerTateTwistEquiv K n hh).bijective

end TensorPower

end TauCeti
