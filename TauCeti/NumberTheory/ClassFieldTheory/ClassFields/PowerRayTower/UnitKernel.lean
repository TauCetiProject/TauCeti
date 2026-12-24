/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.TransitionKernel

/-!
# The unit kernel at each level of the ray class tower of `p^∞ 𝔣`

Let `K` be a number field, `p` a natural number and `𝔣` a modulus of `K` whose finite part is prime
to `p`. At each level `n` of the tower of moduli `pⁿ 𝔣`, the kernel of the transition map
`Cl_{pⁿ 𝔣} → Cl_𝔣` is the group of units modulo `pⁿ`, divided by the image of the units
`U_𝔣 = unitsCongruenceSubgroup 𝔣` of `𝓞 K` congruent to one modulo `𝔣`:

```text
1 → (𝓞 K ⧸ pⁿ)ˣ / (image of U_𝔣) → Cl_{pⁿ 𝔣} → Cl_𝔣 → 1
```

is exact. The left map `rayTowerUnitsRayClass` sends the class of `u` to the ray class of `(α)` for
any `α` in `𝓞 K` that is `1` modulo the finite part of `𝔣`, is `u` modulo `pⁿ`, and is positive at
the real places of `𝔣`; it is the case `𝔫 = pⁿ 𝔣`, `𝔪 = 𝔣`, `I = (pⁿ)` of
`TauCeti.GlobalNumberFields.coprimeResidueRayClass`. Such `α` exist, even
totally positive, and generate an ideal prime to `pⁿ 𝔣`
(`exists_rayTower_coe_eq_span_singleton_and_mk_eq`). These maps commute with the transition maps of
the tower (`classMap_rayTowerUnitsRayClass`), providing the level-wise compatibility input for
describing the kernel of restriction `Gal(K(p^∞ 𝔣)/K) → Gal(K(𝔣)/K)` in the inverse limit (the
limit sequence itself is not proved here).

## Main definitions

* `TauCeti.ClassFieldTheory.rayTowerUnitsRayClass`: the homomorphism
  `(𝓞 K ⧸ pⁿ)ˣ →* RayClassGroup (rayTowerModulus p 𝔣 n)`.

## Main results

* `TauCeti.ClassFieldTheory.range_rayTowerUnitsRayClass`: its image is the kernel of
  `classMap : Cl_{pⁿ 𝔣} → Cl_𝔣`.
* `TauCeti.ClassFieldTheory.ker_rayTowerUnitsRayClass`: its kernel is the image of `U_𝔣`.
* `TauCeti.ClassFieldTheory.classMap_rayTowerUnitsRayClass`: for `m ≤ n` the transition map
  `Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` carries the class of a unit modulo `pⁿ` to the class of its reduction
  modulo `pᵐ`.
* `TauCeti.ClassFieldTheory.idealClass_eq_rayTowerUnitsRayClass`: the left map on the class of
  `u` is the ray class of `(α)` for every `α` that is `1` modulo the finite part of `𝔣`, is `u`
  modulo `pⁿ`, and is positive at the real places of `𝔣`.

Exactness at `Cl_𝔣` is `TauCeti.GlobalNumberFields.classMap_surjective`, and the quotient form of
the sequence is `TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerClassMap`, which applies
to the tower by `TauCeti.ClassFieldTheory.rayTowerUnitsRayClass_eq_coprimeResidueRayClass`.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Theorem 1.7.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] (𝔣 : Modulus K)

omit [NeZero p] in
/-- For `𝔣` prime to `p`, the ideal `(pⁿ)` is coprime to the finite part of `𝔣`. -/
theorem isCoprime_span_pow_finitePart (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)
    (n : ℕ) : IsCoprime (Ideal.span {(p : 𝓞 K) ^ n}) 𝔣.finitePart :=
  Ideal.span_singleton_pow (p : 𝓞 K) n ▸ hcop.pow_left

/-- **The ray class of a unit modulo `pⁿ` at level `n` of the tower.** For `𝔣` prime to `p`, the
class in `Cl_{pⁿ 𝔣}` of a unit `u` modulo `pⁿ` is the ray class of the residue unit of `pⁿ 𝔣` that
reduces to `u` modulo `pⁿ` and to one modulo the finite part of `𝔣`: the ray class of `(α)` for any
`α ≡ u mod pⁿ` that is `1` modulo the finite part of `𝔣` and positive at the real places of `𝔣`
(`idealClass_eq_rayTowerUnitsRayClass`). -/
def rayTowerUnitsRayClass (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) (n : ℕ) :
    (𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ n})ˣ →* RayClassGroup (rayTowerModulus p 𝔣 n) :=
  coprimeResidueRayClass (rayTowerModulus_finitePart p 𝔣 n)
    (isCoprime_span_pow_finitePart p 𝔣 hcop n)

/-- `rayTowerUnitsRayClass` at level `n` is `coprimeResidueRayClass` for the decomposition of the
finite part of `pⁿ 𝔣` as the product of `(pⁿ)` and the finite part of `𝔣`. -/
theorem rayTowerUnitsRayClass_eq_coprimeResidueRayClass
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) (n : ℕ) :
    rayTowerUnitsRayClass p 𝔣 hcop n =
      coprimeResidueRayClass (rayTowerModulus_finitePart p 𝔣 n)
        (isCoprime_span_pow_finitePart p 𝔣 hcop n) :=
  (rfl)

/-- **Exactness at `Cl_{pⁿ 𝔣}`.** For `𝔣` prime to `p`, the image of `rayTowerUnitsRayClass` at
level `n` is the kernel of the transition map `Cl_{pⁿ 𝔣} → Cl_𝔣`. -/
theorem range_rayTowerUnitsRayClass (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)
    (n : ℕ) :
    (rayTowerUnitsRayClass p 𝔣 hcop n).range = (classMap (dvd_rayTowerModulus p 𝔣 n)).ker := by
  rw [rayTowerUnitsRayClass_eq_coprimeResidueRayClass]
  exact range_coprimeResidueRayClass _ (rayTowerModulus_infinitePart p 𝔣 n).subset _ _

/-- **Exactness at the units modulo `pⁿ`.** For `𝔣` prime to `p`, the kernel of
`rayTowerUnitsRayClass` at level `n` is the image in `(𝓞 K ⧸ pⁿ)ˣ` of the units of `𝓞 K` congruent
to one modulo `𝔣`. -/
theorem ker_rayTowerUnitsRayClass (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)
    (n : ℕ) :
    (rayTowerUnitsRayClass p 𝔣 hcop n).ker =
      (unitsCongruenceSubgroup 𝔣).map
        (Units.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K) ^ n}) : 𝓞 K →* _)) := by
  rw [rayTowerUnitsRayClass_eq_coprimeResidueRayClass]
  exact ker_coprimeResidueRayClass (dvd_rayTowerModulus p 𝔣 n)
    (rayTowerModulus_infinitePart p 𝔣 n).subset _ _

/-- **The unit kernels commute with the transition maps of the tower.** For `𝔣` prime to `p` and
`m ≤ n`, the transition map `Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` carries the class of a unit modulo `pⁿ` to the
class of its reduction modulo `pᵐ`. -/
@[simp]
theorem classMap_rayTowerUnitsRayClass (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)
    {m n : ℕ} (hmn : m ≤ n) (u : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ n})ˣ) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn) (rayTowerUnitsRayClass p 𝔣 hcop n u) =
      rayTowerUnitsRayClass p 𝔣 hcop m
        (Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow (p : 𝓞 K) hmn)) :
            𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ n} →* 𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ m}) u) := by
  simp only [rayTowerUnitsRayClass_eq_coprimeResidueRayClass]
  exact classMap_coprimeResidueRayClass _ _ _ _ _ _ u

/-- **The left map is the ray class of a principal ideal.** Let `𝔣` be prime to `p`. If an
integral ideal prime to `pⁿ 𝔣` is generated by some `α` that is `1` modulo the finite part of `𝔣`
and positive at the real places of `𝔣`, its ray class in `Cl_{pⁿ 𝔣}` is `rayTowerUnitsRayClass` at
the residue of `α` modulo `pⁿ`. In particular that class depends only on the residue. -/
theorem idealClass_eq_rayTowerUnitsRayClass
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) {n : ℕ}
    {J : integralIdealsPrimeTo (rayTowerModulus p 𝔣 n)} {α : 𝓞 K}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {α})
    (hpos : ∀ w ∈ 𝔣.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (α : K))
    (hα : α - 1 ∈ 𝔣.finitePart)
    {u : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ n})ˣ}
    (hu : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K) ^ n}) α = u) :
    idealClass (rayTowerModulus p 𝔣 n) J = rayTowerUnitsRayClass p 𝔣 hcop n u := by
  rw [rayTowerUnitsRayClass_eq_coprimeResidueRayClass]
  exact idealClass_eq_coprimeResidueRayClass _ _ hJ
    (fun w hw ↦ hpos w (rayTowerModulus_infinitePart p 𝔣 n ▸ hw)) hα hu

/-- **Generators with a prescribed residue exist at each level.** For `𝔣` prime to `p`, every unit
`u` modulo `pⁿ` is the residue of some totally positive `α` in `𝓞 K` congruent to one modulo the
finite part of `𝔣` and generating a nonzero ideal prime to `pⁿ 𝔣`. -/
theorem exists_rayTower_coe_eq_span_singleton_and_mk_eq
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) {n : ℕ}
    (u : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ n})ˣ) :
    ∃ (J : integralIdealsPrimeTo (rayTowerModulus p 𝔣 n)) (α : 𝓞 K),
      (J : Ideal (𝓞 K)) = Ideal.span {α} ∧ IsTotallyPositive (α : K) ∧
        α - 1 ∈ 𝔣.finitePart ∧ Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K) ^ n}) α = u :=
  exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq
    (rayTowerModulus_finitePart p 𝔣 n) (isCoprime_span_pow_finitePart p 𝔣 hcop n) u

end TauCeti.ClassFieldTheory
