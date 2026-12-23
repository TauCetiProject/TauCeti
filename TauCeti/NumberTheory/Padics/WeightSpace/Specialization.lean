/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Specialisation of the completed group algebra of `ℤ_pˣ` at a weight

Let `Λ = ℤ_p[[ℤ_pˣ]]` be the completed group algebra of `ℤ_pˣ` and let `S` be a complete
Hausdorff nonarchimedean topological `ℤ_p`-algebra. This covers both settings in which weights
are studied: complete separated linearly topologised algebras such as the ring of integers of
`ℂ_p`, and complete ultrametric normed `ℤ_p`-algebras with contractive action, such as `ℚ_p`, or
`ℂ_p` with its `ℤ_p`-algebra structure through `ℚ_p`, which are not linearly topologised over
themselves.

A weight `κ : ℤ_pˣ → Sˣ` extends to a unique continuous `ℤ_p`-algebra homomorphism

`TauCeti.WeightSpace.specialization κ : Λ →ₐ[ℤ_p] S`,   `[x] ↦ κ(x)`,

the specialisation of `Λ` at `κ`. It sends the variable `T = [γ] - 1` of `Λ`, where
`γ = exp q`, to the coordinate `T_κ = κ(γ) - 1`
(`TauCeti.WeightSpace.specialization_of_padicUnitsGenerator_sub_one`). Conversely, a continuous
algebra homomorphism `φ : Λ →A[ℤ_p] S` restricts on the group elements to a weight,
`TauCeti.WeightSpace.ofContinuousAlgHom φ`, and the two constructions are inverse to each
other (`TauCeti.WeightSpace.specializationEquiv`): `Λ` represents the weights.

Over a complete separated linearly topologised commutative `ℤ_p`-algebra, combining this with the
adic parametrisation of weights `TauCeti.adicWeightSpaceEquiv` gives the universal property of `Λ`
in coordinates: a homomorphism `η : (ℤ/qℤ)ˣ →* Sˣ` and a topologically nilpotent `z ∈ S` determine
a unique continuous algebra homomorphism `Λ → S` sending `[ω(δ)]` to `η(δ)` and `[γ] - 1` to `z`
(`TauCeti.WeightSpace.existsUnique_continuousAlgHom_of_hasEval`), namely the specialisation at
`TauCeti.WeightSpace.ofHasEval η hz`, which sends `[x]` to `η(x mod q) · (1 + z) ^ s` for
`x = ω(x mod q) exp(q s)`. Over a complete ultrametric normed commutative `ℤ_p`-algebra the same
holds for every `t` with `tⁿ → 0`, through `TauCeti.WeightSpace.ofCoord`
(`TauCeti.WeightSpace.existsUnique_continuousAlgHom_of_tendsto_pow`). Both are instances of the
universal property in coordinates for an arbitrary weight
(`TauCeti.WeightSpace.existsUnique_continuousAlgHom_finiteChar_coord`), which rests on the fact that
a continuous algebra homomorphism out of `Λ` is determined by its values at the `[ω(δ)]` and at `T`
(`TauCeti.WeightSpace.eq_specialization_of_finiteChar_coord`). When both sets of hypotheses hold
there is a single specialisation, and the two weights agree
(`TauCeti.WeightSpace.ofHasEval_eq_ofCoord`).

## Main definitions

* `TauCeti.WeightSpace.specialization κ`: the continuous algebra homomorphism `Λ → S` extending a
  weight `κ`.
* `TauCeti.WeightSpace.ofContinuousAlgHom φ`: the weight `x ↦ φ([x])` of a continuous algebra
  homomorphism `φ : Λ →A[ℤ_p] S`.
* `TauCeti.WeightSpace.specializationEquiv`: the bijection between weights and continuous algebra
  homomorphisms `Λ → S`.

## Main results

* `TauCeti.WeightSpace.specialization_of`, `TauCeti.WeightSpace.continuous_specialization`,
  `TauCeti.WeightSpace.eq_specialization`: the specialisation extends `κ`, is continuous, and is
  the only continuous algebra homomorphism extending `κ`.
* `TauCeti.WeightSpace.specialization_of_padicUnitsGenerator_sub_one`: it sends `T = [γ] - 1` to
  the coordinate of `κ`.
* `TauCeti.WeightSpace.eq_specialization_of_finiteChar_coord`: a continuous algebra homomorphism
  out of `Λ` is determined by its values at the `[ω(δ)]` and at `T`.
* `TauCeti.WeightSpace.existsUnique_continuousAlgHom_finiteChar_coord`: the specialisation at `κ`
  is the unique continuous algebra homomorphism sending `[ω(δ)]` to the finite part of `κ` and `T`
  to its coordinate.
* `TauCeti.WeightSpace.existsUnique_continuousAlgHom_of_hasEval`,
  `TauCeti.WeightSpace.existsUnique_continuousAlgHom_of_tendsto_pow`: the adic and normed
  universal properties of `Λ` in terms of a finite part and a topologically nilpotent coordinate.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.6 and
  Remark 3.47.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public section

open Filter Topology TauCeti.completedGroupAlgebra

namespace TauCeti

namespace WeightSpace

variable {p : ℕ} [Fact p.Prime]

section OfContinuousAlgHom

variable {S : Type*} [Ring S] [Algebra ℤ_[p] S] [TopologicalSpace S]

/-- The weight `x ↦ φ([x])` of a continuous `ℤ_p`-algebra homomorphism
`φ : ℤ_p[[ℤ_pˣ]] → S`: its values at the group elements are units, since `[x]` is. -/
noncomputable def ofContinuousAlgHom (φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S) :
    WeightSpace p S where
  toMonoidHom := ((φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →* S).comp (of ℤ_[p] ℤ_[p]ˣ)).toHomUnits
  continuous_toFun :=
    (MonoidHom.continuous_iff_continuous_val _).2 (φ.continuous.comp (continuous_of _ _))

@[simp]
theorem coe_ofContinuousAlgHom_apply (φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S)
    (x : ℤ_[p]ˣ) : (ofContinuousAlgHom φ x : S) = φ (of ℤ_[p] ℤ_[p]ˣ x) :=
  (rfl)

/-- The coordinate of the weight of `φ` is the image `φ(T)` of the variable `T = [γ] - 1`. -/
@[simp]
theorem coord_ofContinuousAlgHom (φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S) :
    (ofContinuousAlgHom φ).coord = φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) := by
  rw [coord_def, map_sub, map_one, coe_ofContinuousAlgHom_apply]

end OfContinuousAlgHom

section Specialization

variable {S : Type*} [Ring S] [Algebra ℤ_[p] S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [NonarchimedeanAddGroup S] [IsTopologicalRing S]
  [ContinuousSMul ℤ_[p] S]

/-- The *specialisation* of the completed group algebra `ℤ_p[[ℤ_pˣ]]` at a weight `κ`: the unique
continuous `ℤ_p`-algebra homomorphism `ℤ_p[[ℤ_pˣ]] → S` sending each group element `[x]` to
`κ(x)`. -/
noncomputable def specialization (κ : WeightSpace p S) :
    completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →ₐ[ℤ_[p]] S :=
  continuousLiftOfCompleteSpace (κ.unitsVal : ℤ_[p]ˣ →* S) (map_continuous κ.unitsVal)

/-- The specialisation at `κ` sends the group element `[x]` to `κ(x)`. -/
@[simp]
theorem specialization_of (κ : WeightSpace p S) (x : ℤ_[p]ˣ) :
    κ.specialization (of ℤ_[p] ℤ_[p]ˣ x) = κ x := by
  rw [specialization, continuousLiftOfCompleteSpace_of, MonoidHom.coe_ofClass,
    ContinuousMonoidHom.unitsVal_apply]

/-- The specialisation at `κ` is continuous. -/
theorem continuous_specialization (κ : WeightSpace p S) : Continuous κ.specialization :=
  continuous_continuousLiftOfCompleteSpace _ _

/-- **Uniqueness of the specialisation.** A continuous `ℤ_p`-algebra homomorphism
`ℤ_p[[ℤ_pˣ]] → S` sending each group element `[x]` to `κ(x)` is the specialisation at `κ`. -/
theorem eq_specialization (κ : WeightSpace p S)
    {φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →ₐ[ℤ_[p]] S} (hφ : Continuous φ)
    (h : ∀ x : ℤ_[p]ˣ, φ (of ℤ_[p] ℤ_[p]ˣ x) = κ x) : φ = κ.specialization :=
  eq_continuousLiftOfCompleteSpace _ _ hφ fun x ↦ by
    rw [h, MonoidHom.coe_ofClass, ContinuousMonoidHom.unitsVal_apply]

/-- The specialisation at `κ` sends the variable `T = [γ] - 1` of `ℤ_p[[ℤ_pˣ]]`, where
`γ = exp q`, to the coordinate `T_κ = κ(γ) - 1`. -/
@[simp]
theorem specialization_of_padicUnitsGenerator_sub_one (κ : WeightSpace p S) :
    κ.specialization (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) = κ.coord := by
  rw [map_sub, map_one, specialization_of, coord_def]

/-- Specialising at the weight of a continuous algebra homomorphism `φ` gives back `φ`. -/
@[simp]
theorem specialization_ofContinuousAlgHom
    (φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S) :
    (ofContinuousAlgHom φ).specialization = φ :=
  (eq_specialization _ φ.continuous fun x ↦ (coe_ofContinuousAlgHom_apply φ x).symm).symm

/-- The weight of the specialisation at `κ` is `κ`. -/
@[simp]
theorem ofContinuousAlgHom_specialization (κ : WeightSpace p S) :
    ofContinuousAlgHom ⟨κ.specialization, κ.continuous_specialization⟩ = κ := by
  ext x
  simp

/-- **A continuous algebra homomorphism out of `ℤ_p[[ℤ_pˣ]]` is determined by the finite part and
the variable `T`.** A continuous `ℤ_p`-algebra homomorphism `φ : ℤ_p[[ℤ_pˣ]] → S` that agrees with
`κ` on the group elements `[ω(δ)]` of the section `ω = TauCeti.padicUnitsSection p` and sends
`T = [γ] - 1` to the coordinate `T_κ` is the specialisation at `κ`. -/
theorem eq_specialization_of_finiteChar_coord (κ : WeightSpace p S)
    {φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →ₐ[ℤ_[p]] S} (hφ : Continuous φ)
    (hη : ∀ δ, φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsSection p δ)) = κ.finiteChar δ)
    (hT : φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) = κ.coord) : φ = κ.specialization := by
  have h : ofContinuousAlgHom ⟨φ, hφ⟩ = κ := by
    refine ext_finiteChar_coord (MonoidHom.ext fun δ ↦ Units.ext ?_) ?_
    · rw [finiteChar_apply, coe_ofContinuousAlgHom_apply, ContinuousAlgHom.coe_mk', hη]
    · rw [coord_ofContinuousAlgHom, ContinuousAlgHom.coe_mk', hT]
  subst h
  exact (specialization_ofContinuousAlgHom ⟨φ, hφ⟩).symm

variable (p S) in
/-- **The completed group algebra represents the weights.** Weights of `ℤ_pˣ` with values in a
complete Hausdorff nonarchimedean `ℤ_p`-algebra `S` correspond to the continuous `ℤ_p`-algebra
homomorphisms `ℤ_p[[ℤ_pˣ]] → S`, through the specialisation and the restriction to the group
elements. -/
noncomputable def specializationEquiv :
    WeightSpace p S ≃ (completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S) where
  toFun κ := ⟨κ.specialization, κ.continuous_specialization⟩
  invFun := ofContinuousAlgHom
  left_inv := ofContinuousAlgHom_specialization
  right_inv φ := ContinuousAlgHom.coe_inj.1 (specialization_ofContinuousAlgHom φ)

@[simp]
theorem coe_specializationEquiv_apply (κ : WeightSpace p S) :
    ⇑(specializationEquiv p S κ) = κ.specialization :=
  (rfl)

@[simp]
theorem specializationEquiv_symm_apply (φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S) :
    (specializationEquiv p S).symm φ = ofContinuousAlgHom φ :=
  (rfl)

/-- **The universal property of `ℤ_p[[ℤ_pˣ]]` in coordinates.** For a weight `κ`, the
specialisation at `κ` is the unique continuous `ℤ_p`-algebra homomorphism `ℤ_p[[ℤ_pˣ]] → S`
sending `[ω(δ)]` to the finite part `κ.finiteChar δ` and `T = [γ] - 1` to the coordinate `T_κ`,
where `ω` is the section `TauCeti.padicUnitsSection p` and `γ = exp q`. -/
theorem existsUnique_continuousAlgHom_finiteChar_coord (κ : WeightSpace p S) :
    ∃! φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S,
      (∀ δ, φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsSection p δ)) = κ.finiteChar δ) ∧
      φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) = κ.coord :=
  ⟨specializationEquiv p S κ, ⟨fun δ ↦ by simp, by simp⟩,
    fun φ ⟨hη, hT⟩ ↦ ContinuousAlgHom.coe_inj.1
      (eq_specialization_of_finiteChar_coord κ φ.continuous hη hT)⟩

end Specialization

section Normed

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

/-- **The normed universal property of `ℤ_p[[ℤ_pˣ]]`.** Over a complete ultrametric normed
commutative `ℤ_p`-algebra `R` with contractive action, a homomorphism `η : (ℤ/qℤ)ˣ →* Rˣ` and an
element `t ∈ R` with `tⁿ → 0` determine a unique continuous `ℤ_p`-algebra homomorphism
`ℤ_p[[ℤ_pˣ]] → R` sending `[ω(δ)]` to `η(δ)` and `T = [γ] - 1` to `t`, where `ω` is the section
`TauCeti.padicUnitsSection p` and `γ = exp q`. It is the specialisation at the weight
`TauCeti.WeightSpace.ofCoord η t ht`. -/
theorem existsUnique_continuousAlgHom_of_tendsto_pow (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ)
    {t : R} (ht : Tendsto (t ^ ·) atTop (𝓝 0)) :
    ∃! φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] R,
      (∀ δ, φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsSection p δ)) = η δ) ∧
      φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) = t := by
  have h := existsUnique_continuousAlgHom_finiteChar_coord (ofCoord η t ht)
  rwa [finiteChar_ofCoord, coord_ofCoord] at h

end Normed

section Adic

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra ℤ_[p] S]
  [ContinuousSMul ℤ_[p] S]

/-- **The adic universal property of `ℤ_p[[ℤ_pˣ]]`.** Over a complete separated linearly
topologised commutative `ℤ_p`-algebra `S`, a homomorphism `η : (ℤ/qℤ)ˣ →* Sˣ` and an element
`z ∈ S` at which power series over `ℤ_p` can be evaluated determine a unique continuous
`ℤ_p`-algebra homomorphism `ℤ_p[[ℤ_pˣ]] → S` sending `[ω(δ)]` to `η(δ)` and `T = [γ] - 1` to `z`,
where `ω` is the section `TauCeti.padicUnitsSection p` and `γ = exp q`. It is the specialisation
at the weight `TauCeti.WeightSpace.ofHasEval η hz`, which sends `[x]` to `η(x mod q) · (1 + z) ^ s`
for `x = ω(x mod q) exp(q s)`. -/
theorem existsUnique_continuousAlgHom_of_hasEval (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ)
    {z : S} (hz : PowerSeries.HasEval z) :
    ∃! φ : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ →A[ℤ_[p]] S,
      (∀ δ, φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsSection p δ)) = η δ) ∧
      φ (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) = z := by
  have := IsLinearTopology.nonarchimedeanAddGroup S (M := S)
  have h := existsUnique_continuousAlgHom_finiteChar_coord (ofHasEval η hz)
  rwa [finiteChar_ofHasEval, coord_ofHasEval] at h

end Adic

/-! ### Checks

The trivial weight specialises `T` to `0` and every group element to `1`. Over `ℚ_p`, which is
normed but not linearly topologised over itself, the weight `x ↦ x` specialises `[x]` to `x` and
`T` to `γ - 1 = exp q - 1`. -/

example {S : Type*} [Ring S] [Algebra ℤ_[p] S] [UniformSpace S] [IsUniformAddGroup S]
    [CompleteSpace S] [T2Space S] [NonarchimedeanAddGroup S] [IsTopologicalRing S]
    [ContinuousSMul ℤ_[p] S] (x : ℤ_[p]ˣ) :
    (1 : WeightSpace p S).specialization (of ℤ_[p] ℤ_[p]ˣ x) = 1 ∧
      (1 : WeightSpace p S).specialization (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) = 0 := by
  simp

example (x : ℤ_[p]ˣ) :
    (inclusion ℚ_[p]).specialization (of ℤ_[p] ℤ_[p]ˣ x) = (x : ℤ_[p]) ∧
      (inclusion ℚ_[p]).specialization (of ℤ_[p] ℤ_[p]ˣ (padicUnitsGenerator p) - 1) =
        ((padicUnitsGenerator p : ℤ_[p]) : ℚ_[p]) - 1 := by
  simp [coord_def]

end WeightSpace

end TauCeti
