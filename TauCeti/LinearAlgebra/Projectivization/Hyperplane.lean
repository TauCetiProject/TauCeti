/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Projectivization.Independence

/-!
# Hyperplanes of `K^ι` and the action of the general linear group

The linear hyperplanes of the coordinate space `ι → K` are the points of the dual projective
space: the class `[a]` of a nonzero row vector `a` stands for the hyperplane
`ker a = {x | a ⬝ᵥ x = 0}`, and proportional row vectors give the same hyperplane. This file
introduces the type `TauCeti.Hyperplane K ι` of these classes, a copy of `ℙ K (ι → K)` that
carries the action of `GL ι K` on hyperplanes rather than on lines: an invertible matrix `g` sends
the hyperplane `ker a` to its image `g (ker a) = ker (a ᵥ* g⁻¹)`, so
`g • [a] = [a ᵥ* g⁻¹]`. The action on lines `g • [v] = [g *ᵥ v]`, which Mathlib puts on
`ℙ K (ι → K)` itself, is a different action, and the separate type keeps the two apart.

For a topological field `K` the hyperplanes carry the quotient topology of `ℙ K (ι → K)` and
`GL ι K` acts by homeomorphisms. For `K` a finite extension of `ℚ_p`, the locally constant
functions on tuples of hyperplanes are the setting of the Schneider–Stuhler presentation of the
generalized Steinberg representations of `GL_{d+1}(K)`.

## Main definitions

* `TauCeti.Hyperplane K ι`: the hyperplanes of `ι → K`, as classes of nonzero row vectors.
* `TauCeti.Hyperplane.mk a ha`: the hyperplane with equation `a`.
* `TauCeti.Hyperplane.submodule H`: the hyperplane `H` as a submodule of `ι → K`.
* The action of `GL ι K` on `TauCeti.Hyperplane K ι`, `g • [a] = [a ᵥ* g⁻¹]`.
* `TauCeti.Hyperplane.toProjectivizationHomeomorph`: for a topological field `K`, the
  hyperplanes are homeomorphic to `ℙ K (ι → K)`.

## Main results

* `TauCeti.Hyperplane.mem_submodule_mk`: `x ∈ ker a ↔ a ⬝ᵥ x = 0`.
* `TauCeti.Hyperplane.submodule_injective`, `TauCeti.Hyperplane.finrank_submodule_add_one`: a
  hyperplane is determined by its kernel, which has codimension one.
* `TauCeti.Hyperplane.mem_submodule_smul`: the action is the geometric one, `x ∈ g • H` exactly
  when `g⁻¹ • x ∈ H`.
* `TauCeti.Hyperplane.independent_smul_iff`: the action preserves and reflects linear
  independence of families of equations.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace TauCeti

/-- The linear hyperplanes of `ι → K`, as classes `[a]` of nonzero row vectors `a` up to nonzero
scalars, the class `[a]` standing for the hyperplane `{x | a ⬝ᵥ x = 0}`. As a type this is
`ℙ K (ι → K)`, with the action of `GL ι K` on hyperplanes, `g • [a] = [a ᵥ* g⁻¹]`. -/
def Hyperplane (K ι : Type*) [DivisionRing K] : Type _ :=
  ℙ K (ι → K)

namespace Hyperplane

variable {K ι : Type*}

section DivisionRing

variable [DivisionRing K]

/-- A hyperplane as the projective point of its equations. -/
def toProjectivization : Hyperplane K ι ≃ ℙ K (ι → K) :=
  Equiv.refl _

/-- The hyperplane with equation `a`, for a nonzero row vector `a`. -/
def mk (a : ι → K) (ha : a ≠ 0) : Hyperplane K ι :=
  toProjectivization.symm (Projectivization.mk K a ha)

@[simp]
theorem toProjectivization_mk (a : ι → K) (ha : a ≠ 0) :
    toProjectivization (mk a ha) = Projectivization.mk K a ha :=
  (rfl)

@[simp]
theorem toProjectivization_symm_mk (a : ι → K) (ha : a ≠ 0) :
    toProjectivization.symm (Projectivization.mk K a ha) = mk a ha :=
  (rfl)

/-- Every hyperplane has an equation. -/
@[elab_as_elim]
theorem ind {P : Hyperplane K ι → Prop} (h : ∀ (a : ι → K) (ha : a ≠ 0), P (mk a ha)) :
    ∀ H, P H :=
  Projectivization.ind h

/-- Two equations define the same hyperplane exactly when they are proportional. -/
theorem mk_eq_mk_iff (a b : ι → K) (ha : a ≠ 0) (hb : b ≠ 0) :
    mk a ha = mk b hb ↔ ∃ c : Kˣ, c • b = a :=
  Projectivization.mk_eq_mk_iff K a b ha hb

end DivisionRing

section Field

variable [Field K] [Fintype ι]

/-- The hyperplane `H = [a]` as the submodule `{x | a ⬝ᵥ x = 0}` of `ι → K`; the kernel does not
depend on the chosen equation. -/
noncomputable def submodule (H : Hyperplane K ι) : Submodule K (ι → K) :=
  LinearMap.ker (dotProductBilin K K (toProjectivization H).rep)

/-- A vector lies on the hyperplane `[a]` exactly when `a ⬝ᵥ x = 0`. -/
@[simp]
theorem mem_submodule_mk {a : ι → K} (ha : a ≠ 0) {x : ι → K} :
    x ∈ (mk a ha).submodule ↔ a ⬝ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K a ha
  simp [submodule, ← hc, Units.smul_def]

/-- A hyperplane is determined by its points: distinct hyperplanes have distinct kernels. -/
theorem submodule_injective :
    Function.Injective (submodule : Hyperplane K ι → Submodule K (ι → K)) := by
  classical
  intro H H'
  induction H using ind with | h a ha => ?_
  induction H' using ind with | h b hb => ?_
  intro h
  have hle : ⨅ _ : Unit, LinearMap.ker (dotProductBilin K K a) ≤
      LinearMap.ker (dotProductBilin K K b) := fun x hx ↦ by
    have hx : x ∈ (mk a ha).submodule := by simpa using hx
    rw [h, mem_submodule_mk] at hx
    simpa using hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <| by
    simpa using mem_span_of_iInf_ker_le_ker hle
  have hab : c • a = b := funext fun i ↦ by simpa using congr($hc (Pi.single i 1))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hb (by simp [← hab])
  exact ((mk_eq_mk_iff b a hb ha).2 ⟨Units.mk0 c hc0, by simpa [Units.smul_def]⟩).symm

/-- Two hyperplanes are equal exactly when their kernels are. -/
@[simp]
theorem submodule_inj {H H' : Hyperplane K ι} : H.submodule = H'.submodule ↔ H = H' :=
  submodule_injective.eq_iff

/-- A hyperplane has codimension one. -/
theorem finrank_submodule_add_one (H : Hyperplane K ι) :
    Module.finrank K H.submodule + 1 = Fintype.card ι := by
  rw [← Module.finrank_fintype_fun_eq_card K]
  refine Module.Dual.finrank_ker_add_one_of_ne_zero fun h ↦
    (toProjectivization H).rep_ne_zero (dotProduct_eq_zero _ fun w ↦ ?_)
  simpa using congr($h w)

variable [DecidableEq ι]

/-- The general linear group acts on hyperplanes by `g • [a] = [a ᵥ* g⁻¹]`, sending the
hyperplane `ker a` to its image under `g`. -/
instance : SMul (GL ι K) (Hyperplane K ι) where
  smul g H := toProjectivization.symm <| (toProjectivization H).map
    (Matrix.vecMulLinear ((g⁻¹ : GL ι K) : Matrix ι ι K))
    (Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit)

/-- The equation of `g • H` is the equation of `H` times `g⁻¹`. -/
theorem toProjectivization_smul (g : GL ι K) (H : Hyperplane K ι) :
    toProjectivization (g • H) = (toProjectivization H).map
      (Matrix.vecMulLinear ((g⁻¹ : GL ι K) : Matrix ι ι K))
      (Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit) :=
  (rfl)

@[simp]
theorem smul_mk (g : GL ι K) {a : ι → K} (ha : a ≠ 0) :
    g • mk a ha = mk (a ᵥ* ((g⁻¹ : GL ι K) : Matrix ι ι K))
      ((map_ne_zero_iff (Matrix.vecMulLinear _)
        (Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit)).2 ha) :=
  Projectivization.map_mk _ (Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit) _ _

instance : MulAction (GL ι K) (Hyperplane K ι) where
  one_smul H := by
    induction H using ind with
    | h a ha => simp
  mul_smul g h H := by
    induction H using ind with
    | h a ha => simp [Matrix.vecMul_vecMul]

/-- The action is the geometric one: `x` lies on `g • H` exactly when `g⁻¹ • x` lies on `H`, that
is, `g • H` is the image of `H` under `g`. -/
@[simp]
theorem mem_submodule_smul (g : GL ι K) (H : Hyperplane K ι) {x : ι → K} :
    x ∈ (g • H).submodule ↔ g⁻¹ • x ∈ H.submodule := by
  induction H using ind with
  | h a ha => simp [Units.smul_def, Matrix.dotProduct_mulVec]

/-- The action of `GL ι K` preserves and reflects linear independence of families of
equations. -/
@[simp]
theorem independent_smul_iff {α : Type*} (g : GL ι K) (H : α → Hyperplane K ι) :
    Projectivization.Independent (fun i ↦ toProjectivization (g • H i)) ↔
      Projectivization.Independent (fun i ↦ toProjectivization (H i)) :=
  Projectivization.independent_map_iff (x := fun i ↦ toProjectivization (H i))
    (f := Matrix.vecMulLinear ((g⁻¹ : GL ι K) : Matrix ι ι K))
    (Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit)

end Field

section Topology

variable [TopologicalSpace K]

instance [DivisionRing K] : TopologicalSpace (Hyperplane K ι) :=
  inferInstanceAs (TopologicalSpace (ℙ K (ι → K)))

/-- The hyperplanes carry the topology of `ℙ K (ι → K)`: `toProjectivization` is a
homeomorphism, along which topological properties of projective space transfer to hyperplanes. -/
def toProjectivizationHomeomorph [DivisionRing K] : Hyperplane K ι ≃ₜ ℙ K (ι → K) where
  toEquiv := toProjectivization
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
theorem coe_toProjectivizationHomeomorph [DivisionRing K] :
    ⇑(toProjectivizationHomeomorph : Hyperplane K ι ≃ₜ ℙ K (ι → K)) = toProjectivization :=
  (rfl)

@[simp]
theorem coe_toProjectivizationHomeomorph_symm [DivisionRing K] :
    ⇑(toProjectivizationHomeomorph : Hyperplane K ι ≃ₜ ℙ K (ι → K)).symm =
      toProjectivization.symm :=
  (rfl)

/-- `GL ι K` acts on the hyperplanes by homeomorphisms. -/
instance [Field K] [ContinuousAdd K] [ContinuousMul K] [Fintype ι] [DecidableEq ι] :
    ContinuousConstSMul (GL ι K) (Hyperplane K ι) where
  continuous_const_smul g :=
    Projectivization.continuous_map (f := Matrix.vecMulLinear ((g⁻¹ : GL ι K) : Matrix ι ι K))
      (Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit)
      (continuous_id.matrix_vecMul continuous_const)

end Topology

end Hyperplane

end TauCeti
