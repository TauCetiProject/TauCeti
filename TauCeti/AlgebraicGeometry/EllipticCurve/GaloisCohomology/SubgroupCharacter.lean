/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Basic
public import TauCeti.Topology.Algebra.GroupAction.Discrete
public import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-!
# The characters of a Galois-stable subgroup of prime order

Let `W` be a Weierstrass curve over a field `K`, `p` a prime, `G_K = AbsoluteGaloisGroup K` and
`C` a `G_K`-stable subgroup of order `p` of `E(Kˢ)[p]`. Then `G_K` acts on the cyclic group `C` of
order `p` through a character, the **kernel character**

```text
W.kernelCharacter C hC hCp : G_K →* (ZMod p)ˣ,      σ • P = φ_C(σ) • P   (P ∈ C).
```

When `W` is elliptic and `p` is invertible in `K`, `E(Kˢ)[p]` has `p²` points, so the quotient
`E(Kˢ)[p] ⧸ C` is cyclic of order `p` as well, and `G_K` acts on it through the **quotient
character** `W.quotientCharacter C hC hp hCp`, with `σ • Q ≡ ψ_C(σ) • Q` modulo `C`. Both are
instances of `TauCeti.cyclicActionCharacter`, so no generator of `C` or of the quotient is chosen:
each character is read off any nonzero point of `C`, respectively any point outside `C`
(`WeierstrassCurve.kernelCharacter_eq_of_smul_eq`,
`WeierstrassCurve.quotientCharacter_eq_of_smul_sub_mem`). They are continuous for the Krull
topology and trivial on the Galois group of the division field `K(E[p])`.

The two characters multiply to the mod-`p` cyclotomic character (Mathlib's
`modularCyclotomicCharacter` on `Kˢ`), `φ_C · ψ_C = ω_p`
(`WeierstrassCurve.kernelCharacter_mul_quotientCharacter`). For `P` generating `C` and `Q ∉ C`,
Galois equivariance of the Weil pairing gives
`e_p(P, Q) ^ ω_p(σ) = e_p(σ P, σ Q) = e_p(P, Q) ^ (φ_C(σ) ψ_C(σ))`, since `C` is isotropic, and
`e_p(P, Q)` is a primitive `p`-th root of unity because the pairing is nondegenerate. So the
determinant of `G_K` acting on `E[p]` is the cyclotomic character, read on a Galois-stable line.

The kernel of an isogeny of degree `p` defined over `K`, read on the points over `Kˢ`, is such a
subgroup.

## Main definitions

* `WeierstrassCurve.kernelCharacter`: the character `φ_C` by which `G_K` acts on `C`.
* `WeierstrassCurve.quotientCharacter`: the character `ψ_C` by which `G_K` acts on `E[p] ⧸ C`.

## Main results

* `WeierstrassCurve.smul_eq_kernelCharacter_nsmul`,
  `WeierstrassCurve.smul_sub_quotientCharacter_nsmul_mem`: the defining equations.
* `WeierstrassCurve.kernelCharacter_eq_one_iff`, `WeierstrassCurve.quotientCharacter_eq_one_iff`:
  the kernels of the characters.
* `WeierstrassCurve.kernelCharacter_eq_one_iff_exists_baseTorsionCoeff_mem`: `φ_C = 1` exactly
  when `C` has a nonzero rational point.
* `WeierstrassCurve.continuous_kernelCharacter`, `WeierstrassCurve.continuous_quotientCharacter`:
  the characters are continuous.
* `WeierstrassCurve.fixingSubgroup_divisionField_le_ker_kernelCharacter`,
  `WeierstrassCurve.fixingSubgroup_divisionField_le_ker_quotientCharacter`: they are trivial on
  `Gal(Kˢ/K(E[p]))`.
* `WeierstrassCurve.smul_kummerCoeff_eq_kernelCharacter_mul_quotientCharacter_nsmul`: `G_K` acts
  on `μ_p` through `φ_C · ψ_C`.
* `WeierstrassCurve.kernelCharacter_mul_quotientCharacter`: `φ_C · ψ_C = ω_p`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1.
* A. A. Burungale, S. Kobayashi, K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti

variable {K : Type*} [Field K] (W : WeierstrassCurve K) {p : ℕ} [hp' : Fact p.Prime]

/-! ### The kernel character -/

section Kernel

variable (C : AddSubgroup (W.TorsionCoeff p))
  (hC : ∀ σ : AbsoluteGaloisGroup K, ∀ P ∈ C, σ • P ∈ C) (hCp : Nat.card C = p)

/-- **The kernel character** `φ_C : G_K → (ℤ/p)ˣ` of a `G_K`-stable subgroup `C` of order `p` of
`E(Kˢ)[p]`: the character by which `G_K` acts on the cyclic group `C`, so that `σ • P = φ_C(σ) • P`
for `P ∈ C` (`WeierstrassCurve.smul_eq_kernelCharacter_nsmul`). -/
def kernelCharacter : AbsoluteGaloisGroup K →* (ZMod p)ˣ :=
  let _ := C.restrictDistribMulAction hC
  have := isAddCyclic_of_prime_card hCp
  cyclicActionCharacter hCp

/-- **The defining equation of the kernel character**: `σ • P = φ_C(σ) • P` for `P ∈ C`. -/
theorem smul_eq_kernelCharacter_nsmul (σ : AbsoluteGaloisGroup K) {P : W.TorsionCoeff p}
    (hP : P ∈ C) :
    σ • P = ((W.kernelCharacter C hC hCp σ : (ZMod p)ˣ) : ZMod p).val • P := by
  let _ := C.restrictDistribMulAction hC
  have := isAddCyclic_of_prime_card hCp
  exact congrArg Subtype.val (smul_eq_cyclicActionCharacter_nsmul hCp σ ⟨P, hP⟩)

/-- **The kernel character is read off any nonzero point of `C`**: if `σ • P = c • P` for some
`P ≠ O` in `C`, then `φ_C(σ) = c`. -/
theorem kernelCharacter_eq_of_smul_eq {σ : AbsoluteGaloisGroup K} {P : W.TorsionCoeff p}
    (hP : P ∈ C) (hP0 : P ≠ 0) {c : (ZMod p)ˣ} (h : σ • P = (c : ZMod p).val • P) :
    W.kernelCharacter C hC hCp σ = c := by
  let _ := C.restrictDistribMulAction hC
  have := isAddCyclic_of_prime_card hCp
  refine cyclicActionCharacter_eq_of_smul_eq hCp (a := ⟨P, hP⟩) ?_ (Subtype.ext (by simpa))
  exact addOrderOf_eq_prime ((congrArg (· • _) hCp).symm.trans card_nsmul_eq_zero')
    fun h0 ↦ hP0 (congrArg Subtype.val h0)

/-- **The kernel of the kernel character**: `φ_C(σ) = 1` exactly when `σ` fixes every point of
`C`. -/
theorem kernelCharacter_eq_one_iff {σ : AbsoluteGaloisGroup K} :
    W.kernelCharacter C hC hCp σ = 1 ↔ ∀ P ∈ C, σ • P = P := by
  let _ := C.restrictDistribMulAction hC
  have := isAddCyclic_of_prime_card hCp
  rw [kernelCharacter, cyclicActionCharacter_eq_one_iff, Subtype.forall]
  simp [Subtype.ext_iff]

include hCp in
/-- **`C` has a nonzero point**, since it has prime order `p`. -/
theorem exists_mem_ne_zero_of_natCard_eq : ∃ P ∈ C, P ≠ 0 := by
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hCp]; exact hp'.out.ne_zero)
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (by rw [hCp]; exact hp'.out.one_lt)
  obtain ⟨⟨P, hP⟩, hP0⟩ := exists_ne (0 : C)
  exact ⟨P, hP, fun h ↦ hP0 (Subtype.ext h)⟩

/-- **The kernel character is trivial exactly when `C` has a nonzero rational point**: `φ_C = 1`
if and only if `C` contains the image of a point `T ≠ O` of `E(K)[p]`. Since `C` has prime order,
such a point generates it. -/
theorem kernelCharacter_eq_one_iff_exists_baseTorsionCoeff_mem [DecidableEq K] :
    W.kernelCharacter C hC hCp = 1 ↔
      ∃ T : AddSubgroup.torsionBy W.toAffine.Point p, T ≠ 0 ∧ W.baseTorsionCoeff p T ∈ C := by
  constructor
  · intro h
    -- A nonzero point of `C`, fixed by every `σ`, is rational.
    obtain ⟨P, hP, hP0⟩ := W.exists_mem_ne_zero_of_natCard_eq C hCp
    obtain ⟨T, hT⟩ := W.exists_baseTorsionCoeff_eq_of_forall_smul_eq fun σ ↦
      (W.kernelCharacter_eq_one_iff C hC hCp).1 (by rw [h, one_apply]) P hP
    refine ⟨T, fun hT0 ↦ hP0 ?_, hT ▸ hP⟩
    rw [← hT, hT0, map_zero]
  · rintro ⟨T, hT0, hT⟩
    have : Fact (1 < p) := ⟨hp'.out.one_lt⟩
    refine MonoidHom.ext fun σ ↦ W.kernelCharacter_eq_of_smul_eq C hC hCp hT
      (fun h ↦ hT0 (W.baseTorsionCoeff_injective p (h.trans (map_zero _).symm))) ?_
    rw [smul_baseTorsionCoeff, one_apply, Units.val_one, ZMod.val_one, one_smul]

/-- **The kernel character is continuous** for the Krull topology on `G_K`. -/
theorem continuous_kernelCharacter : Continuous (W.kernelCharacter C hC hCp) := by
  let _ := C.restrictDistribMulAction hC
  have := isAddCyclic_of_prime_card hCp
  have := AddSubgroup.restrictDistribMulAction_continuousSMul C hC
  exact continuous_cyclicActionCharacter hCp

/-- **The kernel character is trivial on the Galois group of `K(E[p])`.** -/
theorem fixingSubgroup_divisionField_le_ker_kernelCharacter :
    (W.divisionField p).fixingSubgroup ≤ (W.kernelCharacter C hC hCp).ker := fun _ hσ ↦
  (W.kernelCharacter_eq_one_iff C hC hCp).2 fun P _ ↦
    (W.mem_fixingSubgroup_divisionField_iff (m := p)).1 hσ P

end Kernel

/-! ### The quotient character -/

section Quotient

variable [W.IsElliptic] (C : AddSubgroup (W.TorsionCoeff p))
  (hC : ∀ σ : AbsoluteGaloisGroup K, ∀ P ∈ C, σ • P ∈ C) (hp : IsUnit (p : K))
  (hCp : Nat.card C = p)

include hp hCp in
/-- **The quotient character** `ψ_C : G_K → (ℤ/p)ˣ` of a `G_K`-stable subgroup `C` of order `p` of
`E(Kˢ)[p]`, for `W` elliptic and `p` invertible in `K`: the character by which `G_K` acts on the
cyclic group `E(Kˢ)[p] ⧸ C` of order `p`, so that `σ • Q ≡ ψ_C(σ) • Q` modulo `C`
(`WeierstrassCurve.smul_sub_quotientCharacter_nsmul_mem`). -/
def quotientCharacter : AbsoluteGaloisGroup K →* (ZMod p)ˣ :=
  let _ := C.quotientDistribMulAction hC
  have := isAddCyclic_of_prime_card (W.natCard_quotient_torsionCoeff C hp hCp)
  cyclicActionCharacter (W.natCard_quotient_torsionCoeff C hp hCp)

include hp hCp in
/-- **Some point of `E(Kˢ)[p]` lies outside `C`**, since `E(Kˢ)[p]` has `p²` points and `C` only
`p`. -/
theorem exists_notMem_of_natCard_eq : ∃ Q : W.TorsionCoeff p, Q ∉ C := by
  by_contra! h
  have := hCp ▸ Nat.card_congr (Equiv.subtypeUnivEquiv h)
  rw [W.natCard_torsionCoeff hp] at this
  exact absurd this (by nlinarith [hp'.out.two_le])

/-- **The defining equation of the quotient character**: `σ • Q - ψ_C(σ) • Q ∈ C` for every
`Q ∈ E(Kˢ)[p]`. -/
theorem smul_sub_quotientCharacter_nsmul_mem (σ : AbsoluteGaloisGroup K) (Q : W.TorsionCoeff p) :
    σ • Q - ((W.quotientCharacter C hC hp hCp σ : (ZMod p)ˣ) : ZMod p).val • Q ∈ C := by
  let _ := C.quotientDistribMulAction hC
  have := isAddCyclic_of_prime_card (W.natCard_quotient_torsionCoeff C hp hCp)
  have h := smul_eq_cyclicActionCharacter_nsmul (W.natCard_quotient_torsionCoeff C hp hCp) σ
    (Q : W.TorsionCoeff p ⧸ C)
  rw [AddSubgroup.quotientDistribMulAction_smul_mk, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_iff_sub_mem] at h
  exact h

/-- **The quotient character is read off any point outside `C`**: if `σ • Q - c • Q ∈ C` for
some `Q ∉ C`, then `ψ_C(σ) = c`. -/
theorem quotientCharacter_eq_of_smul_sub_mem {σ : AbsoluteGaloisGroup K} {Q : W.TorsionCoeff p}
    (hQ : Q ∉ C) {c : (ZMod p)ˣ} (h : σ • Q - (c : ZMod p).val • Q ∈ C) :
    W.quotientCharacter C hC hp hCp σ = c := by
  let _ := C.quotientDistribMulAction hC
  have := isAddCyclic_of_prime_card (W.natCard_quotient_torsionCoeff C hp hCp)
  refine cyclicActionCharacter_eq_of_smul_eq _ (a := (Q : W.TorsionCoeff p ⧸ C)) ?_ ?_
  · refine addOrderOf_eq_prime ((congrArg (· • _)
      (W.natCard_quotient_torsionCoeff C hp hCp)).symm.trans card_nsmul_eq_zero') ?_
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  · rwa [AddSubgroup.quotientDistribMulAction_smul_mk, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_iff_sub_mem]

/-- **The kernel of the quotient character**: `ψ_C(σ) = 1` exactly when `σ • Q - Q ∈ C` for every
`Q ∈ E(Kˢ)[p]`. -/
theorem quotientCharacter_eq_one_iff {σ : AbsoluteGaloisGroup K} :
    W.quotientCharacter C hC hp hCp σ = 1 ↔ ∀ Q : W.TorsionCoeff p, σ • Q - Q ∈ C := by
  let _ := C.quotientDistribMulAction hC
  have := isAddCyclic_of_prime_card (W.natCard_quotient_torsionCoeff C hp hCp)
  rw [quotientCharacter, cyclicActionCharacter_eq_one_iff, QuotientAddGroup.mk_surjective.forall]
  simp [QuotientAddGroup.eq_iff_sub_mem]

/-- **The quotient character is continuous** for the Krull topology on `G_K`. -/
theorem continuous_quotientCharacter : Continuous (W.quotientCharacter C hC hp hCp) := by
  let _ := C.quotientDistribMulAction hC
  have := isAddCyclic_of_prime_card (W.natCard_quotient_torsionCoeff C hp hCp)
  have := AddSubgroup.quotientDistribMulAction_continuousSMul C hC
  have := QuotientAddGroup.discreteTopology (isOpen_discrete (C : Set (W.TorsionCoeff p)))
  exact continuous_cyclicActionCharacter _

/-- **The quotient character is trivial on the Galois group of `K(E[p])`.** -/
theorem fixingSubgroup_divisionField_le_ker_quotientCharacter :
    (W.divisionField p).fixingSubgroup ≤ (W.quotientCharacter C hC hp hCp).ker := fun _ hσ ↦
  (W.quotientCharacter_eq_one_iff C hC hp hCp).2 fun Q ↦ by
    rw [(W.mem_fixingSubgroup_divisionField_iff (m := p)).1 hσ Q, sub_self]
    exact C.zero_mem

/-! ### The product of the characters -/

/-- **`G_K` acts on `μ_p` through `φ_C · ψ_C`**: `σ • ζ = ζ ^ (φ_C(σ) ψ_C(σ))` for every `p`-th root
of unity `ζ` of `Kˢ`, written additively in `TauCeti.KummerCoeff K p`. The Weil pairing `e_p(P, Q)`
of a nonzero `P ∈ C` with a point `Q ∉ C` generates `μ_p`, and equivariance of the pairing computes
the action of `σ` on it, `C` being isotropic. -/
theorem smul_kummerCoeff_eq_kernelCharacter_mul_quotientCharacter_nsmul
    (σ : AbsoluteGaloisGroup K) (x : KummerCoeff K p) :
    σ • x = ((W.kernelCharacter C hC hCp σ * W.quotientCharacter C hC hp hCp σ : (ZMod p)ˣ) :
      ZMod p).val • x := by
  have := isAddCyclic_of_prime_card hCp
  -- A nonzero point `P` of `C` and a point `Q` outside `C`.
  obtain ⟨P, hP, hP0⟩ := W.exists_mem_ne_zero_of_natCard_eq C hCp
  obtain ⟨Q, hQ⟩ := W.exists_notMem_of_natCard_eq C hp hCp
  set a := ((W.kernelCharacter C hC hCp σ : (ZMod p)ˣ) : ZMod p).val
  set b := ((W.quotientCharacter C hC hp hCp σ : (ZMod p)ˣ) : ZMod p).val
  set z := W.torsionCoeffWeilPairing p hp P Q
  -- `e_p(P, Q)` generates `μ_p`.
  have hz : AddSubgroup.zmultiples z = ⊤ :=
    zmultiples_eq_top_of_prime_card (natCard_kummerCoeff hp)
      (W.torsionCoeffWeilPairing_ne_zero hp hP0 fun h ↦ hQ (AddSubgroup.zmultiples_le.2 hP h))
  -- `σ • e_p(P, Q) = e_p(σ P, σ Q) = e_p(a • P, b • Q + c) = (a b) • e_p(P, Q)`, with `c ∈ C`.
  have hσz : σ • z = (a * b) • z := by
    obtain ⟨c, hc, hσQ⟩ : ∃ c ∈ C, σ • Q = b • Q + c :=
      ⟨_, W.smul_sub_quotientCharacter_nsmul_mem C hC hp hCp σ Q, (add_sub_cancel _ _).symm⟩
    rw [← torsionCoeffWeilPairing_smul, W.smul_eq_kernelCharacter_nsmul C hC hCp σ hP, hσQ]
    simp only [z, map_nsmul, map_add, smul_apply,
      torsionCoeffWeilPairing_eq_zero_of_mem hp hP hc]
    rw [nsmul_zero, add_zero, smul_smul, mul_comm]
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hz ▸ AddSubgroup.mem_top x)
  rw [smul_comm, hσz, Units.val_mul, ZMod.val_mul, ← mod_natCard_nsmul, natCard_kummerCoeff hp,
    smul_comm]

/-- **The product of the kernel and quotient characters is the cyclotomic character**,
`φ_C · ψ_C = ω_p`: for `σ ∈ G_K`, `φ_C(σ) ψ_C(σ)` is the value at `σ` of Mathlib's mod-`p`
cyclotomic character of `Kˢ`, the exponent by which `σ` acts on the `p`-th roots of unity. The
hypothesis `hμ`, that `Kˢ` has `p` roots of unity of order dividing `p`, is the one Mathlib's
`modularCyclotomicCharacter` is built from; it holds as `p` is invertible in `K`
(`HasEnoughRootsOfUnity.natCard_rootsOfUnity`). -/
theorem kernelCharacter_mul_quotientCharacter
    (hμ : Nat.card (rootsOfUnity p (SeparableClosure K)) = p) (σ : AbsoluteGaloisGroup K) :
    W.kernelCharacter C hC hCp σ * W.quotientCharacter C hC hp hCp σ =
      modularCyclotomicCharacter (SeparableClosure K) hμ σ.toRingEquiv := by
  refine Units.ext (modularCyclotomicCharacter.unique _ hμ σ.toRingEquiv fun t ht ↦ ?_)
  have h := congrArg (fun v : KummerCoeff K p ↦ ((v.toMul : (SeparableClosure K)ˣ) :
    SeparableClosure K)) <|
    W.smul_kummerCoeff_eq_kernelCharacter_mul_quotientCharacter_nsmul C hC hp hCp σ
      (.ofMul ⟨t, ht⟩)
  simpa [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def] using h

end Quotient

end WeierstrassCurve
