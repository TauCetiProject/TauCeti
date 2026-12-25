/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.Data
public import TauCeti.Analysis.VonNeumannAlgebra.Modular.Commutation
public import TauCeti.Analysis.VonNeumannAlgebra.SpatialAction

/-!
# The modular action from the transported commutant

For a cyclic separating vector Ω, let `J` and `U` be the conjugation and modular group of its
closed self-adjoint orbit. A single family of inclusions suffices to realize these operators
on the algebra. If `U t` conjugates `J M′ J` into `M` at every time, then `J M J = M′` and
`U t` normalizes `M`. The converse holds as well.

`BoundedModularData` records the canonical triple of `ClosedSubmodule.IsBoundedModularData`
together with these algebraic properties. Its action is the restriction of conjugation
given by `VonNeumannAlgebra.spatialAction`. Each automorphism is normal, its orbits are
strong-star continuous, and it preserves the vector functional without normalizing Ω.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemmas 4.8–4.9 and Theorem 4.2.
-/

open scoped ComplexOrder InnerProductSpace
open ClosedSubmodule StarSubalgebra

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- The bounded modular data of the closed self-adjoint orbit, with the commutant
equality and invariance of the algebra under modular time. -/
public structure BoundedModularData (M : VonNeumannAlgebra H) (Ω : H) where
  /-- Modular conjugation. -/
  J : H ≃ₗᵢ⋆[ℂ] H
  /-- The average of the real projections onto the orbit closure and its imaginary translate. -/
  P : Op
  /-- The modular unitaries. -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  /-- The polar, projection and regularized phase identities. -/
  data : (M.selfAdjointOrbitClosure Ω).IsBoundedModularData J P U
  /-- Conjugation by `J` carries the commutant onto the algebra. -/
  conjOperator_mem_iff : ∀ y : Op, J.conjOperator y ∈ M ↔ y ∈ M.commutant
  /-- Conjugation by each modular unitary preserves the algebra. -/
  mapsTo : ∀ t, Set.MapsTo (U t).conjStarAlgEquiv (M : Set _) (M : Set _)

attribute [simp] BoundedModularData.conjOperator_mem_iff

variable {M : VonNeumannAlgebra H} {Ω : H}

/-- The modular data of a cyclic separating vector act on the algebra exactly when
the conjugated commutant is carried into the algebra at every modular time. -/
public theorem nonempty_boundedModularData_iff (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    Nonempty (BoundedModularData M Ω) ↔
      ∀ t y, y ∈ M.commutant → ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv
        ((standardSubspace hc hs).modularConjugation.conjOperator y) ∈ M := by
  let S := standardSubspace hc hs
  have data := (standardSubspace hc hs).isBoundedModularData
  rw [toClosedSubmodule_standardSubspace] at data
  constructor
  · rintro ⟨d⟩ t y hy
    obtain ⟨hj, _, hu⟩ := d.data.unique data
    rw [← hj, ← hu]
    exact d.mapsTo t ((d.conjOperator_mem_iff y).mpr hy)
  · intro h
    have geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω,
        S.modularConjugation v ∈
          (M.selfAdjointOrbitClosure (S.modularConjugation Ω)).symplComp := by
      rw [modularConjugation_standardSubspace_apply_self hc hs]
      simpa only [S, toClosedSubmodule_standardSubspace] using
        fun v => (S.modularConjugation_mem_symplComp_iff v).mpr
    have incl : ∀ y ∈ M.commutant, S.modularConjugation.conjOperator y ∈ M := by
      have h0 : S.modularGroup 0 = .refl ℂ H := LinearIsometryEquiv.ext S.modularGroup_zero_apply
      have hzero := h 0
      rw [h0, LinearIsometryEquiv.conjStarAlgEquiv_refl] at hzero
      simpa only [StarAlgEquiv.coe_refl, id_eq] using hzero
    refine ⟨⟨_, _, _, data, hs.conjOperator_mem_iff geo incl, ?_⟩⟩
    intro t x hx
    exact (hs.conjStarAlgEquiv_mem_iff geo incl (S.modularGroup t) (h t)
      (by rw [S.modularGroup_symm]; exact h (-t)) x).mpr hx

namespace BoundedModularData

/-- The three bounded identities determine the entire realization. -/
public instance instSubsingleton : Subsingleton (BoundedModularData M Ω) where
  allEq
    | ⟨_, _, _, h, _, _⟩, ⟨_, _, _, h', _, _⟩ => by
      obtain ⟨rfl, rfl, rfl⟩ := h.unique h'
      rfl

variable (d : BoundedModularData M Ω)

/-- The real orbit and its symplectic complement determine the conjugation
uniquely once its real quadratic form on the orbit is required to be nonnegative. -/
public theorem eq_J_iff {j : H ≃ₗᵢ⋆[ℂ] H} :
    j = d.J ↔ Function.Involutive j ∧
      (∀ v, v ∈ M.selfAdjointOrbitClosure Ω ↔ j v ∈ (M.selfAdjointOrbitClosure Ω).symplComp) ∧
      (∀ v ∈ M.selfAdjointOrbitClosure Ω, 0 ≤ (inner ℂ v (j v)).re) := by
  obtain ⟨S, e, hj, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp d.data
  rw [hj, S.eq_modularConjugation_iff, e]

/-- The modular conjugation fixes the distinguished vector. -/
@[simp] public theorem J_apply_self : d.J Ω = Ω :=
  d.data.conj_apply_eq_self_of_mem_symplComp (by simp) (by simp)

/-- Every modular unitary fixes the distinguished vector. -/
@[simp] public theorem U_apply_self (t : ℝ) : d.U t Ω = Ω :=
  d.data.apply_eq_self_of_mem_symplComp (by simp) (by simp) t

/-- The modular conjugation is its own inverse on vectors. -/
@[simp] public theorem J_apply_apply (x : H) : d.J (d.J x) = x := (d.eq_J_iff.mp rfl).1 x

/-- The inverse antiunitary is the same modular conjugation. -/
@[simp] public theorem J_symm : d.J.symm = d.J :=
  LinearIsometryEquiv.ext fun x => d.J.symm_apply_eq.mpr (d.J_apply_apply x).symm

/-- Conjugating an operator twice by the modular conjugation fixes it. -/
@[simp] public theorem conjOperator_conjOperator (a : H →L[ℂ] H) :
    d.J.conjOperator (d.J.conjOperator a) = a := by
  simpa only [LinearIsometryEquiv.conjOperator_symm, d.J_symm] using
    d.J.conjOperator.apply_symm_apply a

/-- Conjugation takes precisely the algebra onto its commutant. -/
@[simp high] public theorem conjOperator_mem_commutant_iff (a : H →L[ℂ] H) :
    d.J.conjOperator a ∈ M.commutant ↔ a ∈ M := by
  rw [← d.conjOperator_mem_iff, d.conjOperator_conjOperator]

/-- Every element of the commutant is of the form `J x J` for an algebra element. -/
public theorem mem_commutant_iff (y : H →L[ℂ] H) :
    y ∈ M.commutant ↔ ∃ x ∈ M, ∀ v, y v = d.J (x (d.J v)) := by
  refine ⟨fun h => ⟨_, (d.conjOperator_mem_iff y).mpr h, fun v => by simp⟩, ?_⟩
  rintro ⟨x, hx, he⟩
  have h : y = d.J.conjOperator x := ContinuousLinearMap.ext fun v => by simp [he]
  exact h.symm ▸ (d.conjOperator_mem_commutant_iff x).mpr hx

/-- The modular group on the standard real subspace associated to a realization. -/
private theorem exists_modularGroup :
    ∃ S : StandardSubspace H, d.U = S.modularGroup := by
  obtain ⟨S, e, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp d.data
  have h := d.data
  rw [← e] at h
  exact ⟨S, h.eq_modularGroup⟩

/-- Addition of times corresponds to composition of the implementing unitaries. -/
@[simp] public theorem U_add_apply (s t : ℝ) (v : H) :
    d.U (s + t) v = d.U s (d.U t v) := by
  obtain ⟨S, h⟩ := d.exists_modularGroup
  rw [h, S.modularGroup_add_apply]

/-- The implementing unitaries have continuous orbits. -/
public theorem continuous_U_apply (v : H) : Continuous fun t => d.U t v := by
  obtain ⟨S, h⟩ := d.exists_modularGroup
  rw [h]
  exact S.continuous_modularGroup_apply v

private noncomputable def representation : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H) :=
  MonoidHom.mk' (fun t : Multiplicative ℝ => d.U t.toAdd)
    fun s t => LinearIsometryEquiv.ext (d.U_add_apply s.toAdd t.toAdd)

/-- The implementing unitary at zero fixes every vector. -/
@[simp] public theorem U_zero_apply (v : H) : d.U 0 v = v :=
  DFunLike.congr_fun (map_one d.representation) v

/-- Reversing modular time gives the inverse unitary. -/
@[simp] public theorem U_symm (t : ℝ) : (d.U t).symm = d.U (-t) :=
  (map_inv d.representation (Multiplicative.ofAdd t)).symm

/-- The modular automorphisms of the algebra, parametrized by real time. -/
public noncomputable def modularAction (t : ℝ) : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra :=
  M.spatialAction d.representation (fun s => d.mapsTo s.toAdd) (Multiplicative.ofAdd t)

/-- The modular action is implemented by conjugation with the modular unitaries. -/
@[simp, norm_cast] public theorem coe_modularAction_apply (t : ℝ) (a : M.toStarSubalgebra) :
    (d.modularAction t a : H →L[ℂ] H) = (d.U t).conjStarAlgEquiv a :=
  M.coe_spatialAction_apply d.representation (fun s => d.mapsTo s.toAdd)
    (Multiplicative.ofAdd t) a

/-- The action on a vector, with the inverse expressed by reversing modular time. -/
public theorem modularAction_apply_apply (t : ℝ) (a : M.toStarSubalgebra) (v : H) :
    (d.modularAction t a).val v = d.U t (a.val (d.U (-t) v)) :=
  M.spatialAction_apply_apply d.representation (fun s => d.mapsTo s.toAdd)
    (Multiplicative.ofAdd t) a v

/-- Addition of modular times acts by composition. -/
@[simp] public theorem modularAction_add_apply (s t : ℝ) (a : M.toStarSubalgebra) :
    d.modularAction (s + t) a = d.modularAction s (d.modularAction t a) :=
  DFunLike.congr_fun (map_mul (M.spatialAction d.representation (fun r => d.mapsTo r.toAdd))
    (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)) a

/-- Every modular orbit in the algebra is strong-star continuous. -/
public theorem continuous_ofCLM_modularAction (a : M.toStarSubalgebra) :
    Continuous fun t => TauCeti.ContinuousLinearMapStrongStar.ofCLM (d.modularAction t a).val :=
  M.continuous_ofCLM_spatialAction d.representation (fun s => d.mapsTo s.toAdd)
    d.continuous_U_apply a

/-- At time zero the action fixes each algebra element. -/
@[simp] public theorem modularAction_zero_apply (a : M.toStarSubalgebra) :
    d.modularAction 0 a = a :=
  DFunLike.congr_fun (map_one (M.spatialAction d.representation (fun s => d.mapsTo s.toAdd))) a

/-- Surjectivity of the spatial action gives setwise equality under conjugation. -/
public theorem mem_iff_exists_eq_U_apply (t : ℝ) (y : H →L[ℂ] H) :
    y ∈ M ↔ ∃ x ∈ M, ∀ v, y v = d.U t (x (d.U (-t) v)) := by
  have h : (d.U t).conjStarAlgEquiv '' (M : Set _) = (M : Set _) := by
    rw [← coe_mapLinearIsometryEquiv]
    exact congrArg SetLike.coe (M.mapLinearIsometryEquiv_eq_self_of_mapsTo d.representation
      (fun s => d.mapsTo s.toAdd) (Multiplicative.ofAdd t))
  rw [← SetLike.mem_coe, ← h, Set.mem_image]
  simp only [ContinuousLinearMap.ext_iff, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    d.U_symm, eq_comm, SetLike.mem_coe]

/-- The induced automorphism preserves every existing supremum in the Loewner order. -/
public theorem isLUB_image_modularAction (t : ℝ) {S : Set M.toStarSubalgebra}
    {a : M.toStarSubalgebra} :
    IsLUB S a → IsLUB (d.modularAction t '' S) (d.modularAction t a) :=
  M.isLUB_image_spatialAction d.representation (fun s => d.mapsTo s.toAdd)
    (Multiplicative.ofAdd t)

/-- The spatial action preserves the vector functional, without normalizing the vector. -/
public theorem inner_modularAction_apply (t : ℝ) (a : M.toStarSubalgebra) :
    ⟪Ω, (d.modularAction t a).val Ω⟫_ℂ = ⟪Ω, a.val Ω⟫_ℂ := by
  rw [d.modularAction_apply_apply, d.U_apply_self]
  have h := (d.U t).inner_map_map Ω (a.val Ω)
  rwa [d.U_apply_self] at h

/-- Reversing modular time gives the inverse automorphism. -/
@[simp] public theorem modularAction_symm (t : ℝ) :
    (d.modularAction t).symm = d.modularAction (-t) :=
  (map_inv (M.spatialAction d.representation (fun s => d.mapsTo s.toAdd))
    (Multiplicative.ofAdd t)).symm

end BoundedModularData
end VonNeumannAlgebra
