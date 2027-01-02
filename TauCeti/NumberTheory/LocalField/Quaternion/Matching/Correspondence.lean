/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InducedCharacter
public import TauCeti.NumberTheory.LocalField.Quaternion.Matching.Character
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Dual
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Unimodular
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Quaternion
import TauCeti.RingTheory.Polynomial.ScaleRoots
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# What the character identity of the local Jacquet–Langlands correspondence implies

Let `D` be a quaternion division algebra over a nonarchimedean local field `F`. The local
Jacquet–Langlands correspondence relates a representation `ρ` of `Dˣ` to a representation `π` of
`GL₂(F)` when `Θ_π(g) = -tr ρ(u)` at all matching regular elliptic elements `u` and `g`
(`TauCeti.QuaternionAlgebra.HasMatchingCharacter`). This file derives the expected properties of the
correspondence from this identity. Here `ρ` and `π` are smooth, and the coefficients form a field
or, for the contragredients, any commutative ring:

* `π` determines an absolutely irreducible `ρ` up to equivalence, among the irreducible
  representations of `Dˣ`;
* if `ρ` is absolutely irreducible, it has the central character of `π`;
* the contragredients of `ρ` and `π` correspond to each other;
* in characteristic zero, if `ρ ≠ 0`, then `π` is infinite-dimensional and is not induced from the
  Borel subgroup;
* the twists `St ⊗ χ(det)` of the Steinberg representation correspond to the characters `χ ∘ Nrd`
  and to no other irreducible representation.

The existence of a `π` for every `ρ` is not shown here, nor is it shown that `ρ` determines `π`.

The regular elliptic elements are dense in `Dˣ`. This gives the first two statements by the results
of `TauCeti.RepresentationTheory.Smooth.Quaternion`, and it also gives regular elliptic elements
near `1`, where `tr ρ` is the dimension of `ρ`. So a constant value of `Θ_π` at the regular elliptic
elements is `-dim ρ`. The results that only need the density hold over every nondiscrete Hausdorff
topological field with continuous inversion.

## Main results

In the namespace `TauCeti.QuaternionAlgebra`:

* `HasMatchingCharacter.nonempty_equiv`: uniqueness of an absolutely irreducible `ρ`.
* `HasMatchingCharacter.apply_eq_smul_one`: the central character of an absolutely irreducible `ρ`.
* `HasMatchingCharacter.dual`: the contragredient.
* `HasMatchingCharacter.eq_neg_projectiveTrace_id`: constant character values.
* `HasMatchingCharacter.not_finiteDimensional`: in characteristic zero, a `π` matching a nonzero `ρ`
  is infinite-dimensional.
* `HasMatchingCharacter.subsingleton_of_smoothVectors_coind`: in characteristic zero,
  representations induced from the Borel subgroup, for instance principal series representations,
  match only `ρ = 0`.
* `hasMatchingCharacter_charTwist_steinberg_iff`: the twists of the Steinberg representation.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §4 and §15.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.
-/

public section

open Matrix Representation Topology _root_.QuaternionAlgebra
open scoped Quaternion ValuativeRel

namespace TauCeti.QuaternionAlgebra

namespace HasMatchingCharacter

section TopologicalField

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  [IsOpenUnits F] [(𝓝[≠] (0 : F)).NeBot] {c₁ c₂ c₃ : F} [TopologicalSpace ℍ[F,c₁,c₂,c₃]]
  [IsModuleTopology F ℍ[F,c₁,c₂,c₃]] [IsDomain ℍ[F,c₁,c₂,c₃]] [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

section Ring

variable {A W V : Type*} [CommRing A] [AddCommGroup W] [Module A W] [Module.Finite A W]
  [Module.Projective A W] [AddCommGroup V] [Module A V] {ρ : Representation A ℍ[F,c₁,c₂,c₃]ˣ W}
  [ρ.IsSmooth] {π : Representation A (GL (Fin 2) F) V} [π.IsSmooth]
  [π.HasFiniteProjectiveInvariants] {hG : HasCofinalUnitProOrder A (GL (Fin 2) F)}

/-- Every neighbourhood of `1` in `Dˣ` contains a regular elliptic element `u` with a matching `g`
in `GL₂(F)` at which the character of `π` has the value `-tr(id_W)`. -/
theorem exists_hasCharacterValueAt_neg_projectiveTrace_id (h : HasMatchingCharacter ρ π hG)
    {U : Set ℍ[F,c₁,c₂,c₃]ˣ} (hU : U ∈ 𝓝 1) :
    ∃ u ∈ U, ∃ g : GL (Fin 2) F, IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val ∧
      Irreducible g.val.charpoly ∧ g.val.charpoly.Separable ∧
      π.HasCharacterValueAt hG g (-LinearMap.projectiveTrace A W LinearMap.id) := by
  have := IsModuleTopology.isTopologicalRing F ℍ[F,c₁,c₂,c₃]
  -- Near `1` the trace of `ρ` is that of the identity, and regular elliptic elements are dense.
  have hker : (ρ.ker : Set ℍ[F,c₁,c₂,c₃]ˣ) ∈ 𝓝 1 :=
    (IsSmooth.isOpen_ker (ρ := ρ)).mem_nhds (one_mem ρ.ker)
  obtain ⟨u, ⟨hi, hs⟩, huU, huρ⟩ :=
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly c₁ c₂ c₃).inter_nhds_nonempty
      (Filter.inter_mem hU hker)
  have hm := isMatching_companionGL u
  rw [← hm.charpoly_eq] at hi hs
  refine ⟨u, huU, _, hm, hi, hs, ?_⟩
  have := hasMatchingCharacter_iff.1 h u _ hm hi hs
  rwa [MonoidHom.mem_ker.1 huρ] at this

/-- If the character of `π` has the same value `c` at all regular elliptic elements that match an
element of `Dˣ`, then `c = -tr(id_W)`; over a field, `c` is the negative of the dimension of `ρ`.
For instance, over a field of characteristic zero the representations matching the Steinberg
representation have dimension one. -/
theorem eq_neg_projectiveTrace_id (h : HasMatchingCharacter ρ π hG) {c : A}
    (hc : ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F), IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → π.HasCharacterValueAt hG g c) :
    c = -LinearMap.projectiveTrace A W LinearMap.id := by
  obtain ⟨u, _, g, hm, hi, hs, hg⟩ :=
    h.exists_hasCharacterValueAt_neg_projectiveTrace_id Filter.univ_mem
  exact (hc u g hm hi hs).unique hg

end Ring

section Field

variable {k W W' V : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup W'] [Module k W'] [FiniteDimensional k W'] [AddCommGroup V] [Module k V]
  {ρ : Representation k ℍ[F,c₁,c₂,c₃]ˣ W} [ρ.IsSmooth]
  {ρ' : Representation k ℍ[F,c₁,c₂,c₃]ˣ W'} [ρ'.IsSmooth]
  {π : Representation k (GL (Fin 2) F) V} [π.IsSmooth] [π.HasFiniteProjectiveInvariants]
  {hG : HasCofinalUnitProOrder k (GL (Fin 2) F)}

/-- **The local Jacquet–Langlands correspondence is injective**: an absolutely irreducible smooth
representation `ρ` and an irreducible smooth representation `ρ'` of `Dˣ` that satisfy the character
identity with the same `π` are equivalent. -/
theorem nonempty_equiv (h : HasMatchingCharacter ρ π hG) (h' : HasMatchingCharacter ρ' π hG)
    (hρ : ρ.IsAbsolutelyIrreducible) [ρ'.IsIrreducible] : Nonempty (ρ.Equiv ρ') :=
  (nonempty_equiv_iff_forall_character_eq hρ).2 fun u hu hs ↦ by
    simpa [character, LinearMap.projectiveTrace_eq_trace] using h.projectiveTrace_eq h' hu hs

/-- **The local Jacquet–Langlands correspondence preserves central characters**: if the scalar
matrix `z` acts on `π` by `d`, then `z` acts by `d` on every absolutely irreducible smooth `ρ` that
satisfies the character identity with `π`. -/
theorem apply_eq_smul_one (h : HasMatchingCharacter ρ π hG) (hρ : ρ.IsAbsolutelyIrreducible)
    {z : Fˣ} {d : k} (hz : π (GeneralLinearGroup.scalar (Fin 2) z) = d • 1) :
    ρ (Units.map (algebraMap F ℍ[F,c₁,c₂,c₃]).toMonoidHom z) = d • 1 := by
  -- Choose a function on `GL₂(F)` that gives the character values of `π` where they exist.
  let Θ (g : GL (Fin 2) F) : k := Classical.epsilon (π.HasCharacterValueAt hG g)
  have hΘ {g : GL (Fin 2) F} {c : k} (hc : π.HasCharacterValueAt hG g c) : Θ g = c :=
    (Classical.epsilon_spec ⟨c, hc⟩).unique hc
  replace h := hasMatchingCharacter_iff.1 h
  refine apply_eq_smul_one_of_forall_isMatching (Θ := Θ) hρ (fun u g hm hi hs ↦ ?_)
    fun u g hm hi hs ↦ ?_
  · rw [hΘ (h u g hm hi hs), LinearMap.projectiveTrace_eq_trace, character]
  · have hg := h u g hm hi hs
    have hzg : z • g = GeneralLinearGroup.scalar (Fin 2) z * g := by ext; simp [Units.smul_def]
    rw [hzg, hΘ (hg.mul_of_apply_eq_smul (d := d) fun v ↦ by simp [hz]), hΘ hg]

variable [CharZero k]

/-- In characteristic zero, only the zero representation of `Dˣ` satisfies the character identity
with a representation `π` whose character vanishes at the regular elliptic elements that match an
element of `Dˣ`. -/
theorem subsingleton_of_hasCharacterValueAt_zero (h : HasMatchingCharacter ρ π hG)
    (h₀ : ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F), IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → π.HasCharacterValueAt hG g 0) :
    Subsingleton W := by
  have := h.eq_neg_projectiveTrace_id h₀
  rw [LinearMap.projectiveTrace_eq_trace, LinearMap.trace_id] at this
  exact Module.finrank_zero_iff.1 (by simpa using this)

/-- **The local Jacquet–Langlands correspondence takes its values in the infinite-dimensional
representations**: in characteristic zero, a representation `π` that satisfies the character
identity with a nonzero `ρ` is infinite-dimensional. -/
theorem not_finiteDimensional [Nontrivial W] (h : HasMatchingCharacter ρ π hG) :
    ¬ FiniteDimensional k V := by
  intro _
  -- The kernel of `π` is open and normal, so it contains `SL₂(F)`. Hence `π` is trivial at the
  -- elements matching a regular elliptic `u` near `1`, where the identity reads `dim π = -dim ρ`.
  have hker : IsOpen (π.ker : Set (GL (Fin 2) F)) := IsSmooth.isOpen_ker
  have hdet := elementarySubgroup_le_of_normal_of_isOpen hker
  rw [elementarySubgroup_eq_ker_det_of_euclideanDomain] at hdet
  let t (x : Fˣ) : GL (Fin 2) F := GeneralLinearGroup.diagonal (Pi.mulSingle 0 x)
  have ht : Continuous t :=
    continuous_diagGL.comp (continuous_mulSingle (A := fun _ : Fin 2 ↦ Fˣ) 0)
  have hU : {u : ℍ[F,c₁,c₂,c₃]ˣ | t (Units.map (normFormMonoidHom c₁ c₂ c₃) u) ∈ π.ker} ∈ 𝓝 1 :=
    (hker.preimage (ht.comp (continuous_units_map_normFormMonoidHom c₁ c₂ c₃))).mem_nhds
      (by simp [t])
  obtain ⟨u, hu, g, hm, -, -, hg⟩ := h.exists_hasCharacterValueAt_neg_projectiveTrace_id hU
  have hgπ : g ∈ π.ker := by
    have hmem : (t (Units.map (normFormMonoidHom c₁ c₂ c₃) u))⁻¹ * g ∈ π.ker := hdet <| by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hm.det_units_eq]
      simp [t]
    simpa using mul_mem hu hmem
  have := (hasCharacterValueAt_projectiveTrace hG g).unique hg
  rw [MonoidHom.mem_ker.1 hgπ, LinearMap.projectiveTrace_eq_trace,
    LinearMap.projectiveTrace_eq_trace, LinearMap.trace_id, LinearMap.trace_one,
    eq_neg_iff_add_eq_zero] at this
  have h0 : Module.finrank k W = 0 := by norm_cast at this; omega
  exact Module.finrank_pos.ne' h0

end Field

end TopologicalField

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {c₁ c₂ c₃ : K}

/-- **The local Jacquet–Langlands correspondence commutes with contragredients**: if `ρ` and `π`
satisfy the character identity, then so do the dual of `ρ` and the smooth dual of `π`. -/
theorem dual {A W V : Type*} [CommRing A] [AddCommGroup W] [Module A W] [Module.Finite A W]
    [Module.Projective A W] [AddCommGroup V] [Module A V]
    {ρ : Representation A ℍ[K,c₁,c₂,c₃]ˣ W} {π : Representation A (GL (Fin 2) K) V} [π.IsSmooth]
    [π.HasFiniteProjectiveInvariants] {hG : HasCofinalUnitProOrder A (GL (Fin 2) K)}
    (h : HasMatchingCharacter ρ π hG) :
    HasMatchingCharacter (V := π.dual.smoothVectors.toSubmodule) ρ.dual π.smoothDual hG := by
  refine hasMatchingCharacter_iff.2 fun u g hm hi hs ↦ ?_
  have hc : (g⁻¹.val).charpoly = g.val.charpoly.scaleRoots (GeneralLinearGroup.det g)⁻¹.val := by
    have : g⁻¹.val = (GeneralLinearGroup.det g)⁻¹.val • g.val.adjugate := by simp [inv_def]
    rw [this, charpoly_smul_eq_scaleRoots, charpoly_adjugate_fin_two]
  have hg := (hasMatchingCharacter_iff.1 h u⁻¹ g⁻¹ hm.inv
    (hc ▸ hi.scaleRoots (Units.isUnit _)) (hc ▸ hs.scaleRoots (Units.isUnit _))).smoothDual
      fun x μ ↦ HaarMeasureWithValues.rightTranslation_apply_eq_self_of_modularCharacter_eq_one
        (DFunLike.congr_fun GeneralLinearGroup.modularCharacter_eq_one x) μ
  rwa [inv_inv, ← LinearMap.projectiveTrace_dualMap, LinearMap.dualMap_def,
    ← Representation.dual_apply] at hg

section Field

variable [TopologicalSpace ℍ[K,c₁,c₂,c₃]] [IsModuleTopology K ℍ[K,c₁,c₂,c₃]]
  [IsDomain ℍ[K,c₁,c₂,c₃]] [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
  {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k ℍ[K,c₁,c₂,c₃]ˣ W} [ρ.IsSmooth]
  {hG : HasCofinalUnitProOrder k (GL (Fin 2) K)}

/-- **Representations induced from the Borel subgroup are not in the image of the local
Jacquet–Langlands correspondence.** In characteristic zero, only the zero representation of `Dˣ` has
a character matching that of a representation induced from the upper triangular subgroup of
`GL₂(K)`, such as a principal series representation `TauCeti.gl2SmoothPrincipalSeries`. -/
theorem subsingleton_of_smoothVectors_coind [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
    {σ : Representation k (GL2Borel K) V}
    [HasFiniteProjectiveInvariants
      (V := (σ.coind (GL2Borel K).subtype).smoothVectors.toSubmodule)
      (σ.coind (GL2Borel K).subtype).smoothVectors.toRepresentation]
    (h : HasMatchingCharacter (V := (σ.coind (GL2Borel K).subtype).smoothVectors.toSubmodule) ρ
      (σ.coind (GL2Borel K).subtype).smoothVectors.toRepresentation hG) : Subsingleton W :=
  h.subsingleton_of_hasCharacterValueAt_zero fun _ _ _ hi _ ↦
    σ.hasCharacterValueAt_smoothVectors_coind_upperTriangularGroup_zero hG hi

end Field

end LocalField

end HasMatchingCharacter

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {c₁ c₂ c₃ : K} [TopologicalSpace ℍ[K,c₁,c₂,c₃]]
  [IsModuleTopology K ℍ[K,c₁,c₂,c₃]] [IsDomain ℍ[K,c₁,c₂,c₃]] [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
  {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k ℍ[K,c₁,c₂,c₃]ˣ W} [ρ.IsSmooth]
  {hG : HasCofinalUnitProOrder k (GL (Fin 2) K)}

/-- **The preimage of the twists of the Steinberg representation.** An irreducible smooth
representation `ρ` of `Dˣ` satisfies the character identity with `St ⊗ χ(det)` exactly when it is
the character `χ ∘ Nrd`. -/
theorem hasMatchingCharacter_charTwist_steinberg_iff
    [ρ.IsIrreducible] {χ : Kˣ →* kˣ} (hχ : IsSmoothCharacter χ) :
    haveI hdet := hχ.comp (GeneralLinearGroup.continuous_det (n := Fin 2) (R := K))
    haveI := hdet.isSmooth_charTwist ((glTitsSystem K 1).generalizedSteinberg k k ∅)
    haveI := HasFiniteProjectiveInvariants.charTwist
      (ρ := (glTitsSystem K 1).generalizedSteinberg k k ∅) hdet
    HasMatchingCharacter ρ (Representation.charTwist (χ.comp GeneralLinearGroup.det)
        ((glTitsSystem K 1).generalizedSteinberg k k ∅)) hG ↔
      Nonempty (ρ.Equiv
        (ofLinearCharacter (χ.comp (Units.map (normFormMonoidHom c₁ c₂ c₃))))) := by
  have hdet := hχ.comp (GeneralLinearGroup.continuous_det (n := Fin 2) (R := K))
  have := hdet.isSmooth_charTwist ((glTitsSystem K 1).generalizedSteinberg k k ∅)
  have := HasFiniteProjectiveInvariants.charTwist
    (ρ := (glTitsSystem K 1).generalizedSteinberg k k ∅) hdet
  have hSt := hasMatchingCharacter_ofLinearCharacter_charTwist_steinberg
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hG hχ
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ hSt.congr e.symm (.refl _)⟩
  have : (ofLinearCharacter (χ.comp (Units.map (normFormMonoidHom c₁ c₂ c₃)))).IsSmooth :=
    isSmooth_ofLinearCharacter_iff.2 (hχ.comp (continuous_units_map_normFormMonoidHom c₁ c₂ c₃))
  obtain ⟨e⟩ := hSt.nonempty_equiv h
    (isAbsolutelyIrreducible_of_finrank_eq_one _ (Module.finrank_self k))
  exact ⟨e.symm⟩

end TauCeti.QuaternionAlgebra
