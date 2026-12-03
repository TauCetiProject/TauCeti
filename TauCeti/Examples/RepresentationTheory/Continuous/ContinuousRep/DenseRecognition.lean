/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RepresentationTheory.Charpoly
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Checks for recognition on a dense subset

Recognition on a dense subset
(`TauCeti.ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_dense`
and its characteristic-polynomial form) has two hypotheses beyond agreement on the dense subset.
These examples show that neither can be dropped.

* **The trace form needs `n!` invertible.** Over `𝔽₄`, let `ω` be a primitive cube root of unity
  and `χ : ℤ/3 → 𝔽₄^×` the faithful character `a ↦ ω ^ a`. The representations `1 ⊕ 1` and
  `χ ⊕ χ` of `ℤ/3` on `𝔽₄²` are semisimple (Maschke, since `3 ≠ 0` in `𝔽₄`), and both have trace
  `0` everywhere (`2 = 0` in `𝔽₄`), but the generator has characteristic polynomials `(X - 1) ^ 2`
  and `(X - ω) ^ 2`, so they are not equivalent. Here `n = 2` and `2! = 0` in `𝔽₄`. Any topology on
  the finite group `ℤ/3` and on `𝔽₄` that makes the actions continuous (the discrete ones do)
  turns this into a failure of the trace form of recognition.
* **Recognition needs continuity.** Let `Γ = ∏_{i ∈ ℕ} ℤ/2` with the product topology and `D` the
  subgroup of finitely supported sequences, which is dense. The constant sequence `1` is not in
  `D`, so a linear functional on the `𝔽₂`-vector space `Γ` kills `D` and is `1` at `1`; composing
  with `𝔽₂ → 𝔽₃^×`, `a ↦ (-1) ^ a`, gives an abstract character `ψ : Γ → 𝔽₃^×` trivial on `D`
  with `ψ(1) = -1`. The one-dimensional representation through `ψ` agrees with the trivial one
  on `D`, but they are not equivalent, and `ψ` is not continuous.

Both examples go through the scalar representation `scalarRep ψ` of an additive character
`ψ : A → k` on a `k`-module `V`, in which `a` acts by `ψ a`.
-/

public section

noncomputable section

open Representation

namespace TauCeti.Examples.RepresentationTheory.DenseRecognition

/-! ### Scalar representations of additive characters -/

section Scalar

variable {A k V : Type*} [AddCommMonoid A] [Field k] [AddCommGroup V] [Module k V]

/-- The representation of `Multiplicative A` on `V` in which `a` acts by the scalar `ψ a`. -/
def scalarRep (ψ : AddChar A k) : Representation k (Multiplicative A) V :=
  (algebraMap k (Module.End k V)).toMonoidHom.comp ψ.toMonoidHom

/-- In the scalar representation, `a` acts by `ψ a • 1`. -/
theorem scalarRep_apply (ψ : AddChar A k) (a : Multiplicative A) :
    scalarRep (V := V) ψ a = ψ a.toAdd • 1 := by
  simp [scalarRep, Algebra.algebraMap_eq_smul_one]

/-- The character of the scalar representation at `a` is `ψ a` times the dimension. -/
theorem character_scalarRep [FiniteDimensional k V] (ψ : AddChar A k) (a : Multiplicative A) :
    (scalarRep (V := V) ψ).character a = ψ a.toAdd * Module.finrank k V := by
  simp [character, scalarRep_apply, LinearMap.trace_one]

/-- On a nonzero module, a scalar representation in which some `a` acts by a scalar other than
`1` is not equivalent to the trivial representation. -/
theorem isEmpty_equiv_scalarRep_trivial [Nontrivial V] (ψ : AddChar A k) {a : A}
    (ha : ψ a ≠ 1) : IsEmpty ((scalarRep (V := V) ψ).Equiv (trivial k (Multiplicative A) V)) := by
  refine ⟨fun φ ↦ ha ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap (Multiplicative.ofAdd a) v
  rw [trivial_apply, Equiv.coe_toIntertwiningMap, scalarRep_apply, toAdd_ofAdd] at h
  have h' : (ψ a - 1) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact φ.toLinearEquiv.injective (by simpa using h)
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hv)

end Scalar

/-! ### The trace form needs `n!` invertible -/

section TraceForm

variable {k : Type*} [Field k] [CharP k 2] {ω : k}

/-- The faithful character `a ↦ ω ^ a` of `ℤ/3`, for `ω ^ 3 = 1`. -/
abbrev cubeChar (hω : ω ^ 3 = 1) : AddChar (ZMod 3) k :=
  AddChar.zmodChar 3 hω

/-- `χ ⊕ χ`: the representation of `ℤ/3` on `k²` in which `a` acts by `ω ^ a`. -/
abbrev cubeRep (hω : ω ^ 3 = 1) : Representation k (Multiplicative (ZMod 3)) (Fin 2 → k) :=
  scalarRep (cubeChar hω)

/-- `1 ⊕ 1`: the trivial representation of `ℤ/3` on `k²`. -/
abbrev trivRep : Representation k (Multiplicative (ZMod 3)) (Fin 2 → k) :=
  trivial k _ _

/-- In characteristic `2`, `χ ⊕ χ` and `1 ⊕ 1` are semisimple, by Maschke's theorem. -/
theorem isSemisimpleRepresentation_cubeRep_and_trivRep (hω : ω ^ 3 = 1) :
    (cubeRep hω).IsSemisimpleRepresentation ∧ (trivRep (k := k)).IsSemisimpleRepresentation := by
  have h3 : ((3 : ℕ) : k) ≠ 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, Nat.cast_ofNat, CharTwo.two_eq_zero]
    simp
  have : NeZero (Nat.card (Multiplicative (ZMod 3)) : k) := ⟨by
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]⟩
  exact ⟨inferInstance, inferInstance⟩

/-- In characteristic `2`, `χ ⊕ χ` and `1 ⊕ 1` have equal characters: both vanish identically. -/
theorem character_cubeRep_eq_trivRep (hω : ω ^ 3 = 1) (a : Multiplicative (ZMod 3)) :
    (cubeRep hω).character a = (trivRep (k := k)).character a := by
  rw [character_scalarRep, char_trivial, Module.finrank_fin_fun]
  simp [CharTwo.two_eq_zero]

/-- In characteristic `2`, the factorial of the common dimension `2` vanishes. -/
theorem factorial_two_eq_zero : ((Nat.factorial 2 : ℕ) : k) = 0 := by
  simp [Nat.factorial, CharTwo.two_eq_zero]

omit [CharP k 2] in
/-- For `ω ≠ 1`, `χ ⊕ χ` and `1 ⊕ 1` are not equivalent: the generator acts by `ω` on one and by `1`
on the other. -/
theorem isEmpty_equiv_cubeRep_trivRep (hω : ω ^ 3 = 1) (hω₁ : ω ≠ 1) :
    IsEmpty ((cubeRep hω).Equiv (trivRep (k := k))) :=
  isEmpty_equiv_scalarRep_trivial (cubeChar hω) (a := 1) (by
    rw [AddChar.zmodChar_apply, show (1 : ZMod 3).val = 1 from rfl, pow_one]
    exact hω₁)

end TraceForm

/-- A field with four elements contains a primitive cube root of unity. -/
theorem exists_pow_three_eq_one_ne_one {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 4) : ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  classical
  have hu : Fintype.card Kˣ = 3 := by rw [Fintype.card_units, hK]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) 3 (by rw [hu])
  refine ⟨u, ?_, fun h ↦ ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  · have : u = 1 := Units.val_eq_one.1 h
    simp [this] at hu

/-- **The trace form of recognition needs `n!` invertible.** Over `𝔽₄` with a primitive cube root of
unity `ω`, the representations `χ ⊕ χ` and `1 ⊕ 1` of `ℤ/3` on `𝔽₄²` are semisimple of dimension
`2`, with `2! = 0` and equal characters, and are not equivalent. -/
example : ∃ (ω : GaloisField 2 2) (hω : ω ^ 3 = 1),
    ((cubeRep hω).IsSemisimpleRepresentation ∧
      (trivRep (k := GaloisField 2 2)).IsSemisimpleRepresentation) ∧
    ((Nat.factorial 2 : ℕ) : GaloisField 2 2) = 0 ∧
    (∀ a, (cubeRep hω).character a = (trivRep (k := GaloisField 2 2)).character a) ∧
    IsEmpty ((cubeRep hω).Equiv (trivRep (k := GaloisField 2 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]
    rfl
  obtain ⟨ω, hω, hω₁⟩ := exists_pow_three_eq_one_ne_one hK
  exact ⟨ω, hω, isSemisimpleRepresentation_cubeRep_and_trivRep hω, factorial_two_eq_zero,
    character_cubeRep_eq_trivRep hω, isEmpty_equiv_cubeRep_trivRep hω hω₁⟩

/-! ### Recognition needs continuity -/

section Continuity

/-- The finitely supported sequences are dense in `∏_{i ∈ ℕ} M` with the product topology: a
sequence is the limit of its truncations. -/
theorem dense_setOf_support_finite {M : Type*} [Zero M] [TopologicalSpace M] :
    Dense {x : ℕ → M | x.support.Finite} := by
  intro x
  refine mem_closure_of_tendsto (f := fun n i ↦ if i < n then x i else 0) (b := Filter.atTop)
    (tendsto_pi_nhds.2 fun i ↦ tendsto_nhds_of_eventually_eq ?_) (Filter.Eventually.of_forall
      fun n ↦ (Set.finite_lt_nat n).subset fun i hi ↦ ?_)
  · filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [hn]
  · by_contra h
    simp_all

/-- The finitely supported sequences in `ℕ → ZMod 2`, as an `𝔽₂`-subspace: the range of the
coercion from `ℕ →₀ ZMod 2`. -/
abbrev finiteSupport : Submodule (ZMod 2) (ℕ → ZMod 2) :=
  LinearMap.range (Finsupp.lcoeFun (R := ZMod 2) (α := ℕ) (M := ZMod 2))

/-- A sequence lies in `finiteSupport` exactly when its support is finite. -/
theorem mem_finiteSupport_iff {x : ℕ → ZMod 2} : x ∈ finiteSupport ↔ x.support.Finite := by
  refine ⟨?_, fun h ↦ ⟨Finsupp.ofSupportFinite x h, rfl⟩⟩
  rintro ⟨f, rfl⟩
  simp [Finsupp.fun_support_eq]

/-- The constant sequence `1` is not finitely supported. -/
theorem one_notMem_finiteSupport : (1 : ℕ → ZMod 2) ∉ finiteSupport := by
  rw [mem_finiteSupport_iff, Function.support_one]
  exact Set.infinite_univ

/-- **An abstract character trivial on a dense subgroup.** There is an additive character
`ψ : ∏_{i ∈ ℕ} ℤ/2 → 𝔽₃^×` that is trivial on the finitely supported sequences and `-1` at the
constant sequence `1`. -/
theorem exists_addChar_eq_one_of_support_finite :
    ∃ ψ : AddChar (ℕ → ZMod 2) (ZMod 3),
      (∀ x : ℕ → ZMod 2, x.support.Finite → ψ x = 1) ∧ ψ 1 = -1 := by
  obtain ⟨ℓ, hℓ1, hℓ⟩ := Submodule.exists_le_ker_of_notMem one_notMem_finiteSupport
  have hsign : (-1 : ZMod 3) ^ 2 = 1 := by decide
  refine ⟨(AddChar.zmodChar 2 hsign).compAddMonoidHom ℓ.toAddMonoidHom, fun x hx ↦ ?_, ?_⟩
  · have : ℓ x = 0 := hℓ (mem_finiteSupport_iff.2 hx)
    simp [this]
  · have : ℓ 1 = 1 := by
      generalize ℓ 1 = c at hℓ1
      revert c
      decide
    simp [AddChar.zmodChar_apply, this, ZMod.val_one]

/-- A character as in `exists_addChar_eq_one_of_support_finite` is not continuous: a continuous
one would agree with the trivial character on the closure of the finitely supported sequences,
which is everything. -/
theorem not_continuous_of_eq_one_of_support_finite (ψ : AddChar (ℕ → ZMod 2) (ZMod 3))
    (hψ : ∀ x : ℕ → ZMod 2, x.support.Finite → ψ x = 1) (hψ1 : ψ 1 = -1) :
    ¬ Continuous ψ := by
  intro hc
  have h := hc.ext_on dense_setOf_support_finite continuous_const fun x hx ↦ hψ x hx
  have : (-1 : ZMod 3) = 1 := hψ1.symm.trans (congrFun h 1)
  exact absurd this (by decide)

/-- **Recognition needs continuity.** On the dense subgroup of finitely supported sequences of
`∏_{i ∈ ℕ} ℤ/2`, the one-dimensional representation through `ψ` agrees with the trivial one, but
the two are not equivalent, and `ψ` is not continuous. -/
example : ∃ ψ : AddChar (ℕ → ZMod 2) (ZMod 3),
    (∀ x : ℕ → ZMod 2, x.support.Finite →
      scalarRep (V := ZMod 3) ψ (Multiplicative.ofAdd x) =
        trivial (ZMod 3) (Multiplicative (ℕ → ZMod 2)) (ZMod 3) (Multiplicative.ofAdd x)) ∧
    IsEmpty ((scalarRep (V := ZMod 3) ψ).Equiv
      (trivial (ZMod 3) (Multiplicative (ℕ → ZMod 2)) (ZMod 3))) ∧
    ¬ Continuous ψ := by
  obtain ⟨ψ, hψ, hψ1⟩ := exists_addChar_eq_one_of_support_finite
  refine ⟨ψ, fun x hx ↦ ?_, isEmpty_equiv_scalarRep_trivial ψ (a := 1) (by rw [hψ1]; decide),
    not_continuous_of_eq_one_of_support_finite ψ hψ hψ1⟩
  ext
  simp [scalarRep_apply, hψ x hx, trivial_apply]

end Continuity

end TauCeti.Examples.RepresentationTheory.DenseRecognition
