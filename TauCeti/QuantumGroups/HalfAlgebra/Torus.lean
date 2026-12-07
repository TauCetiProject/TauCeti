/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The full torus action on Lusztig's half

For a Cartan datum and a nonzero parameter `q`, the full toral lattice `Y` acts on the half
algebra by sending `θᵢ` to `q^⟨αᵢ,y⟩ θᵢ`. The action descends from the free algebra by diagonal
scaling. It acts by the weight character on each word span of fixed multidegree, and the two
skew derivatives transform by the character of the deleted simple root. At a generic parameter
the kernel is the common annihilator of the simple roots in `Y`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, §1.2 and §3.1, for the radical quotient and
  toral conjugation on the positive generators.
-/

public section

noncomputable section

namespace TauCeti

open QuantizedEnvelopingAlgebra (torusScale torusScale_apply torusScale_zero torusScale_add
  torusScale_neg_simpleTorus)

variable {I X Y K : Type*} [DecidableEq I] [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum I X Y) {q : K} (hq : q ≠ 0)

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half χ hχ

/-- The full toral lattice acts on the positive half by algebra automorphisms. The coefficients
are `torusScale D q (-y)` because `torusScale` gives the conjugation on the negative generators. -/
def halfTorusAction : Multiplicative Y →* (H ≃ₐ[K] H) where
  toFun y := AlgEquiv.ofAlgHom
    (halfScale χ hχ (torusScale D q (-y.toAdd))) (halfScale χ hχ (torusScale D q y.toAdd))
    (by rw [halfScale_comp_halfScale, ← torusScale_add D hq, neg_add_cancel, torusScale_zero,
      halfScale_one])
    (by rw [halfScale_comp_halfScale, ← torusScale_add D hq, add_neg_cancel, torusScale_zero,
      halfScale_one])
  map_one' := by
    ext x
    simp only [AlgEquiv.ofAlgHom_apply, toAdd_one, neg_zero, torusScale_zero, halfScale_one,
      AlgHom.id_apply, AlgEquiv.one_apply]
  map_mul' y z := by
    ext x
    simp only [AlgEquiv.mul_apply, AlgEquiv.ofAlgHom_apply, toAdd_mul, neg_add, torusScale_add D hq]
    rw [← AlgHom.comp_apply, halfScale_comp_halfScale]

/-- The action uses the descended diagonal scaling with the positive toral character. -/
theorem halfTorusAction_toAlgHom (y : Y) :
    (halfTorusAction D hq (Multiplicative.ofAdd y)).toAlgHom =
      halfScale χ hχ (torusScale D q (-y)) := by
  simp only [halfTorusAction, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.toAlgHom_ofAlgHom,
    toAdd_ofAdd]

/-- On a free-algebra representative, the action is the class of its diagonal rescaling. -/
@[simp]
theorem halfTorusAction_halfMk (y : Y) (x : FreeAlgebra K I) :
    halfTorusAction D hq (Multiplicative.ofAdd y) (halfMk χ hχ x) =
      halfMk χ hχ (freeHalfScale (torusScale D q (-y)) x) := by
  rw [← AlgEquiv.coe_toAlgHom, halfTorusAction_toAlgHom, halfScale_halfMk]

/-- The action of `y` multiplies each simple generator by `q^⟨αᵢ,y⟩`. -/
@[simp]
theorem halfTorusAction_generator (y : Y) (i : I) :
    halfTorusAction D hq (Multiplicative.ofAdd y) (halfGenerator χ hχ i) =
      q ^ D.pairing (D.root i) y • halfGenerator χ hχ i := by
  rw [← AlgEquiv.coe_toAlgHom, halfTorusAction_toAlgHom, halfScale_generator]
  simp

/-- The simple toral direction gives the scaling in the skew Leibniz rules. -/
theorem halfTorusAction_simpleTorus_toAlgHom (i : I) :
    (halfTorusAction D hq (Multiplicative.ofAdd (D.simpleTorus i))).toAlgHom =
      halfScale χ hχ (χ i) := by
  rw [halfTorusAction_toAlgHom, torusScale_neg_simpleTorus]

/-- The left skew derivative removes the toral weight of the `i`th simple root. -/
theorem halfRemove_halfTorusAction (y : Y) (i : I) (x : H) :
    halfRemove χ hχ i (halfTorusAction D hq (Multiplicative.ofAdd y) x) =
      q ^ D.pairing (D.root i) y • halfTorusAction D hq (Multiplicative.ofAdd y)
        (halfRemove χ hχ i x) := by
  simp only [← AlgEquiv.coe_toAlgHom, halfTorusAction_toAlgHom, halfRemove_halfScale,
    torusScale_apply, map_neg, neg_neg]

/-- The right skew derivative removes the toral weight of the `i`th simple root. -/
theorem halfRemoveRight_halfTorusAction (y : Y) (i : I) (x : H) :
    halfRemoveRight χ hχ i (halfTorusAction D hq (Multiplicative.ofAdd y) x) =
      q ^ D.pairing (D.root i) y • halfTorusAction D hq (Multiplicative.ofAdd y)
        (halfRemoveRight χ hχ i x) := by
  simp only [← AlgEquiv.coe_toAlgHom, halfTorusAction_toAlgHom, halfRemoveRight_halfScale,
    torusScale_apply, map_neg, neg_neg]

/-- On the span of words of multidegree `ν`, the torus acts by the character of `∑ᵢ νᵢ αᵢ`. -/
theorem halfTorusAction_of_mem_wordSpan (y : Y) {ν : I →₀ ℕ} {x : H}
    (hx : x ∈ GradedAlgebra.wordSpan K (halfGenerator χ hχ) (fun i => Finsupp.single i 1) ν) :
    halfTorusAction D hq (Multiplicative.ofAdd y) x =
      q ^ D.pairing (Finsupp.linearCombination ℕ D.root ν) y • x := by
  let t := halfTorusAction D hq (Multiplicative.ofAdd y)
  let e (ν : I →₀ ℕ) := q ^ D.pairing (Finsupp.linearCombination ℕ D.root ν) y
  have hw (l : List I) : t (l.map (halfGenerator χ hχ)).prod =
      e (l.map (fun i => Finsupp.single i 1)).sum • (l.map (halfGenerator χ hχ)).prod := by
    induction l with
    | nil => simp [e]
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih, t,
        halfTorusAction_generator, e, map_add, Finsupp.linearCombination_single, one_smul,
        LinearMap.add_apply, zpow_add₀ hq, smul_mul_smul_comm]
  have hle : GradedAlgebra.wordSpan K (halfGenerator χ hχ)
      (fun i => Finsupp.single i 1) ν ≤ Module.End.eigenspace t.toLinearMap (e ν) :=
    (GradedAlgebra.wordSpan_le_iff _ _).mpr fun l hl =>
      Module.End.mem_eigenspace_iff.mpr (hl ▸ hw l)
  exact Module.End.mem_eigenspace_iff.mp (hle hx)

/-- At a generic parameter the torus acts trivially exactly on directions that annihilate all
simple roots. -/
theorem halfTorusAction_eq_one_iff (hgen : IsGenericQuantumParameter q) (y : Y) :
    halfTorusAction D hgen.ne_zero (Multiplicative.ofAdd y) = 1 ↔
      ∀ i, D.pairing (D.root i) y = 0 := by
  constructor
  · intro h i
    have hθ := DFunLike.congr_fun h (halfGenerator χ hχ i)
    rw [halfTorusAction_generator, AlgEquiv.one_apply] at hθ
    have hp := congrArg (halfPairing χ hχ (halfGenerator χ hχ i)) hθ
    have hpow : q ^ D.pairing (D.root i) y = q ^ (0 : ℤ) := by simpa using hp
    exact hgen.zpow_injective hpow
  · intro h
    apply AlgEquiv.coe_toAlgHom_injective
    apply half_algHom_ext_generators χ hχ
    intro i
    simp [halfTorusAction_generator, h i]

end TauCeti
