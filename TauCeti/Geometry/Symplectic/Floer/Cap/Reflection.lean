/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading

/-!
# Reflecting raw caps and cap classes

Let `γ` be a loop based at `x`. Reversing its direction gives the loop `γ.symm`, `t ↦ γ (1 - t)`,
which read as a one-periodic loop is the reflected loop `t ↦ γ (-t)`. Reversing every loop of a
disc bounding `γ` gives a disc bounding `γ.symm`: the **reflection** of raw caps
`TauCeti.Floer.RawCap.reflect : RawCap γ → RawCap γ.symm`. On the raw cap of a smooth based cap
`u` it is the raw cap of the reflected cap `(s, t) ↦ u (s, -t)`
(`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_comp_prodMap_neg`).

Reflection reverses the orientation of spheres. Gluing a sphere `a ∈ π₂(X, x)` at the centre of a
disc and then reflecting glues the reversed sphere `-a` to the reflected disc
(`TauCeti.Floer.RawCap.reflect_vadd`), because reversing the loops of a double loop inverts its
class in `π₂(X, x)`
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_mapOfEq_symm`). So reflection negates the sphere
by which two raw caps differ (`TauCeti.Floer.RawCap.reflect_vsub_reflect`), and it descends to the
cap classes of capped Hamiltonian Floer theory (`TauCeti.Floer.SphericalCapClass.reflect`), where
it negates the recapping classes of the period group
(`TauCeti.Floer.SphericalCapClass.reflect_vadd`).

The invariants of a capped orbit change sign under reflection. On a manifold with a closed `C¹`
two-form `σ`:

* the area of the reflected raw cap is minus the area of the raw cap
  (`TauCeti.Floer.RawCap.area_reflect`), and likewise for cap classes
  (`TauCeti.Floer.SphericalCapClass.area_reflect`);
* for a one-periodic Hamiltonian `H`, the capped action of the reflected raw cap for the reflected
  Hamiltonian `H∨_t = -H_{-t}` is minus the capped action
  (`TauCeti.Floer.RawCap.action_reflect`), and likewise for cap classes
  (`TauCeti.Floer.SphericalCapClass.action_reflect`);
* when `σ` is fiberwise nondegenerate and `Φ` is a family of linear maps along `γ` preserving `σ`
  and starting at the identity, such as the linearized flow of `H` along a one-periodic orbit, a
  family `Φ'` along `γ.symm` with `Φ'(t) ∘ Φ(1) = Φ(1 - t)`, such as the linearized flow of `H∨`
  along the reflected orbit, has the opposite Conley–Zehnder index on reflected raw caps
  (`TauCeti.Floer.RawCap.conleyZehnderIndex_reflect`) and cap classes
  (`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`). At a nondegenerate orbit the
  gradings are therefore opposite, `μ_{H∨}(q∨) = -μ_H(q)`
  (`TauCeti.Floer.SphericalCapClass.grading_reflect`).

These are the index and action identities `CZ(H∨, reflected cap) = -CZ(H, cap)` and
`A(H∨, reflected cap) = -A(H, cap)` by which the capped Floer theories of `H` and `H∨` are
compared, read on raw caps and cap classes. Each follows from the corresponding identity for smooth
caps (`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_comp_prodMap_neg` for the index) and the
behaviour of reflection under gluing spheres, without smoothing arbitrary caps: a raw cap is a
sphere glued to the raw cap of a smooth cap, and its reflection is the reversed sphere glued to the
raw cap of the reflected smooth cap (`TauCeti.Floer.RawCap.reflect_eq_vadd_homotopyClass`).

## Main definitions

* `TauCeti.Floer.RawCap.reflect`: the reflection of raw caps.
* `TauCeti.Floer.SphericalCapClass.reflect`: the reflection of cap classes.

## Main results

* `TauCeti.Floer.RawCap.reflect_vadd`, `TauCeti.Floer.SphericalCapClass.reflect_vadd`: reflection
  reverses the glued sphere and the recapping class.
* `TauCeti.Floer.RawCap.reflect_comp`, `TauCeti.Floer.SphericalCapClass.reflect_glue`: reflection
  is natural for gluing a homotopy of loops.
* `TauCeti.Floer.RawCap.reflect_bijective`, `TauCeti.Floer.SphericalCapClass.reflect_bijective`:
  reflection is a bijection.
* `TauCeti.Floer.RawCap.reflect_reflect`, `TauCeti.Floer.SphericalCapClass.reflect_reflect`:
  reflection is an involution, up to the identification `γ.symm.symm = γ`.
* `TauCeti.Floer.IsSmoothBasedCap.homotopyClass_comp_prodMap_neg`,
  `TauCeti.Floer.RawCap.reflect_eq_vadd_homotopyClass`: the reflected raw cap of a smooth cap is
  the raw cap of the reflected smooth cap, and reflection of any raw cap is computed against it.
* `TauCeti.Floer.RawCap.area_reflect`, `TauCeti.Floer.SphericalCapClass.area_reflect`,
  `TauCeti.Floer.RawCap.action_reflect`, `TauCeti.Floer.SphericalCapClass.action_reflect`:
  reflection negates the area and the capped action.
* `TauCeti.Floer.RawCap.conleyZehnderIndex_reflect`,
  `TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`,
  `TauCeti.Floer.SphericalCapClass.grading_reflect`: reflection negates the Conley–Zehnder index
  and the grading.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lectures 1 and 2 (capped periodic orbits, their action and
  Conley–Zehnder index).
* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844
  (naturality of the index under reversal).
-/

public section

noncomputable section

open Set CategoryTheory HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

/-! ### Reflecting raw caps -/

namespace RawCap

section Topological

variable {X : Type*} [TopologicalSpace X] {x : X} {γ : Ω X x}

/-- The **reflection** of a raw cap `D` of a loop `γ`: the raw cap of the reversed loop `γ.symm`
obtained by reversing every loop of a disc in the class of `D`. Reversing the constant loop gives
the constant loop. -/
def reflect (D : RawCap γ) : RawCap γ.symm :=
  (Path.Homotopic.Quotient.map D ⟨Path.symm, Path.continuous_symm⟩).cast rfl Path.refl_symm.symm

/-- The defining equation of `TauCeti.Floer.RawCap.reflect`. -/
theorem reflect_def (D : RawCap γ) :
    reflect D =
      (Path.Homotopic.Quotient.map D ⟨Path.symm, Path.continuous_symm⟩).cast rfl
        Path.refl_symm.symm :=
  (rfl)

/-- The reflection of the raw cap of a disc `P`, a path in the loop space from `γ` to the constant
loop, is the raw cap of the disc whose loops are those of `P` reversed. -/
theorem reflect_mk (P : Path γ (Path.refl x)) :
    reflect (Path.Homotopic.Quotient.mk P) =
      Path.Homotopic.Quotient.mk ((P.map Path.continuous_symm).cast rfl Path.refl_symm.symm) :=
  (rfl)

/-- **Reflection reverses glued spheres.** Gluing a sphere `a ∈ π₂(X, x)` at the centre of a raw cap
and reflecting glues the reversed sphere `-a` at the centre of the reflected raw cap. -/
@[simp]
theorem reflect_vadd (a : Additive (π_ 2 X x)) (D : RawCap γ) :
    reflect (a +ᵥ D) = -a +ᵥ reflect D := by
  -- The loop of loops of `-a` is the loop of loops of `a` with every loop reversed.
  have ha : fundamentalGroupLoopSpaceMulEquiv.symm (-a).toMul =
      FundamentalGroup.mapOfEq ⟨Path.symm, Path.continuous_symm⟩ Path.refl_symm
        (fundamentalGroupLoopSpaceMulEquiv.symm a.toMul) := by
    rw [MulEquiv.symm_apply_eq, fundamentalGroupLoopSpaceMulEquiv_mapOfEq_symm,
      MulEquiv.apply_symm_apply, toMul_neg]
  rw [vadd_def, vadd_def, ha, FundamentalGroup.mapOfEq_apply]
  -- Both sides are classes of concatenations of discs with loops of loops.
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective D
  obtain ⟨β, hβ⟩ := Path.Homotopic.Quotient.mk_surjective
    (fundamentalGroupLoopSpaceMulEquiv.symm a.toMul).asHom
  -- Reduce the projections `(End.of _).asHom` left by `vadd_def` and `mapOfEq_apply`.
  dsimp only
  rw [← hβ, FundamentalGroupoid.comp_eq, FundamentalGroupoid.comp_eq,
    ← Path.Homotopic.Quotient.mk_trans, reflect_mk, reflect_mk, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
  -- Casting a path keeps its values and commutes with concatenation, and so does `Path.map`.
  exact congrArg _ (Path.ext (by rw [Path.cast_coe, Path.map_trans, ← Path.cast_trans,
    Path.cast_coe]))

/-- Reflection is natural for gluing a homotopy of loops `u` to a raw cap: the reflected glued cap
is the reflected raw cap glued to `u` with every loop reversed. -/
@[simp]
theorem reflect_comp {γ₁ γ₂ : Ω X x} (u : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (D : RawCap γ₂) :
    reflect (u ≫ D) = u.map ⟨Path.symm, Path.continuous_symm⟩ ≫ reflect D := by
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective D
  obtain ⟨Q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  rw [FundamentalGroupoid.comp_eq, FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.mk_trans,
    reflect_mk, reflect_mk, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans]
  -- Casting a path keeps its values and commutes with concatenation, and so does `Path.map`.
  exact congrArg _ (Path.ext (by rw [Path.cast_coe, Path.map_trans]; rfl))

/-- **Reflection negates the sphere by which two raw caps differ.** -/
@[simp]
theorem reflect_vsub_reflect (D' D : RawCap γ) : reflect D' -ᵥ reflect D = -(D' -ᵥ D) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  have : Nonempty (RawCap γ.symm) := ⟨reflect D⟩
  conv_lhs => rw [← vsub_vadd D' D, reflect_vadd, vadd_vsub]

/-- **Reflection of raw caps is a bijection.** When `γ` is not contractible, neither is `γ.symm`,
and both sets of raw caps are empty. -/
theorem reflect_bijective : Function.Bijective (reflect : RawCap γ → RawCap γ.symm) :=
  -- a raw cap of `γ.symm` reflects to a raw cap of `γ.symm.symm = γ`
  bijective_of_vadd (Equiv.neg _).bijective reflect_vadd fun ⟨D'⟩ ↦ by
    rw [← Path.symm_symm γ]
    exact ⟨reflect D'⟩

/-- **Reflection is an involution.** Reflecting a raw cap twice gives back the raw cap, read as a
raw cap of `γ.symm.symm`, which is `γ` only up to `Path.symm_symm`. -/
@[simp]
theorem reflect_reflect (D : RawCap γ) :
    reflect (reflect D) = eqToHom (congrArg FundamentalGroupoid.mk (Path.symm_symm γ)) ≫ D := by
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective D
  -- Composing with `eqToHom` along an equality of loops is casting the disc.
  have hcast : ∀ {γ' : Ω X x} (h : γ' = γ) (D : RawCap γ),
      eqToHom (congrArg FundamentalGroupoid.mk h) ≫ D = Path.Homotopic.Quotient.cast D h rfl := by
    rintro _ rfl D
    rw [eqToHom_refl, Category.id_comp, Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [reflect_mk, reflect_mk, hcast (Path.symm_symm γ), ← Path.Homotopic.Quotient.mk_cast]
  -- Every loop of the disc is reversed twice.
  exact congrArg _ (Path.ext (funext fun s ↦ by
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.symm_symm]))

end Topological

end RawCap

/-! ### Reflecting smooth caps -/

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {x : M} {γ : Ω M x}
  {u : ℝ × ℝ → M}

/-- **The raw cap of the reflected cap.** For a smooth based cap `u` of `γ`, the raw cap of the
reflected cap `(s, t) ↦ u (s, -t)` of `γ.symm` is the reflection of the raw cap of `u`. -/
@[simp]
theorem IsSmoothBasedCap.homotopyClass_comp_prodMap_neg (hu : IsSmoothBasedCap I γ u) :
    hu.comp_prodMap_neg.homotopyClass = RawCap.reflect hu.homotopyClass := by
  rw [IsSmoothBasedHomotopy.homotopyClass_def, IsSmoothBasedHomotopy.homotopyClass_def,
    RawCap.reflect_mk]
  refine congrArg _ (Path.ext (funext fun s ↦ Path.ext (funext fun t ↦ ?_)))
  -- At `(s, t)` the reflected cap is `u (s, -t)`, and the reversed loop is `u (s, 1 - t)`.
  simp only [IsSmoothBasedHomotopy.toPath_apply, Path.cast_coe, Path.map_coe,
    Function.comp_apply, Path.symm_apply, Prod.map_apply, id_eq, unitInterval.coe_symm_eq,
    hu.apply_neg]

/-- **Reflecting against a smooth cap.** Writing a raw cap `D` as the sphere `D -ᵥ hu.homotopyClass`
glued to the raw cap of a smooth based cap `u`, its reflection is the reversed sphere glued to the
raw cap of the reflected cap `(s, t) ↦ u (s, -t)`. -/
theorem RawCap.reflect_eq_vadd_homotopyClass (D : RawCap γ) (hu : IsSmoothBasedCap I γ u) :
    reflect D = -(D -ᵥ hu.homotopyClass) +ᵥ hu.comp_prodMap_neg.homotopyClass := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [hu.homotopyClass_comp_prodMap_neg, ← reflect_vadd, vsub_vadd]

end Smooth

/-! ### The area and the action of a reflected raw cap -/

namespace RawCap

section Action

open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] {x : M} {γ : Ω M x}

/-- **Reflection negates the area.** For a closed `C¹` two-form, the area of the reflected raw cap
is minus the area of the raw cap. -/
theorem area_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (h : ∃ u, IsSmoothBasedCap I γ u)
    (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (D : RawCap γ) :
    RawCap.area φ h' (reflect D) = -RawCap.area φ h D := by
  obtain ⟨u, hu⟩ := h
  have : Nonempty (RawCap γ) := ⟨D⟩
  -- Write `D` as a sphere glued to the raw cap of the smooth cap `u`.
  conv_rhs => rw [← vsub_vadd D hu.homotopyClass]
  rw [reflect_eq_vadd_homotopyClass D hu, RawCap.area_vadd hφ hdφ, RawCap.area_vadd hφ hdφ,
    RawCap.area_homotopyClass hφ hdφ, RawCap.area_homotopyClass hφ hdφ,
    hu.rectangleIntegral_comp_prodMap_neg, map_neg, neg_add]

/-- **Reflection negates the capped action.** For a closed `C¹` two-form `σ` and a one-periodic
Hamiltonian `Ham`, the capped action of the reflected raw cap of the reversed loop `γ.symm`, for
the reflected Hamiltonian `Ham∨_t = -Ham_{-t}`, is minus the capped action of the raw cap. -/
theorem action_reflect {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    {Ham : ℝ → M → ℝ} (hHam : ∀ t y, Ham (t + 1) y = Ham t y) (h : ∃ u, IsSmoothBasedCap I γ u)
    (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (D : RawCap γ) :
    action σ (fun t y ↦ -Ham (-t) y) h' (reflect D) = -action σ Ham h D := by
  -- The Hamiltonian term: `∫₀¹ -Ham(-t, γ(1 - t)) dt = -∫₀¹ Ham(t, γ(t)) dt` by periodicity.
  have hint : ∫ t in (0 : ℝ)..1, -Ham (-t) (γ.symm.extend t) =
      -∫ t in (0 : ℝ)..1, Ham t (γ.extend t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t ↦ Ham t (γ.extend t)) 1
    simp only [sub_self, sub_zero] at hcomp
    rw [intervalIntegral.integral_neg, ← hcomp]
    refine congrArg _ (intervalIntegral.integral_congr fun t _ ↦ ?_)
    simp only [Path.extend_symm_apply, ← hHam (-t), neg_add_eq_sub]
  rw [action_def, action_def, area_reflect hσ hdσ h h', hint, neg_add]

end Action

/-! ### The Conley–Zehnder index of a reflected raw cap -/

section ConleyZehnder

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M} {x : M} {γ : Ω M x}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
  {Φ' : ∀ t, TangentSpace I (γ.symm 0) ≃L[ℝ] TangentSpace I (γ.symm t)}

/-- **The reflection identity for raw caps.** Let `Φ` be a family of linear maps along `γ`
preserving `σ` and starting at the identity, such as the linearized flow of a Hamiltonian `H` along
a one-periodic orbit, and `Φ'` a family along `γ.symm` with `Φ'(t) ∘ Φ(1) = Φ(1 - t)`, such as the
linearized flow of the reflected Hamiltonian `H∨_t = -H_{-t}` along the reflected orbit. Then the
Conley–Zehnder index of `Φ'` on the reflected raw cap is minus the index of `Φ` on the raw cap:
`CZ(H∨, reflected cap) = -CZ(H, cap)`. -/
theorem conleyZehnderIndex_reflect (h : σ.IsNondegenerate) (hcap : ∃ u, IsSmoothBasedCap I γ u)
    (hcap' : ∃ u, IsSmoothBasedCap I γ.symm u)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ.symm 0) ↦
      (⟨γ.symm q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ.symm t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ.symm 0) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (D : RawCap γ) :
    conleyZehnderIndex h hcap' hΦ' hΦ'σ (reflect D) =
      -conleyZehnderIndex h hcap hΦ hΦσ D := by
  obtain ⟨u, hu⟩ := hcap
  have : Nonempty (RawCap γ) := ⟨D⟩
  -- Write `D` as a sphere glued to the raw cap of the smooth cap `u`.
  conv_rhs => rw [← vsub_vadd D hu.homotopyClass]
  rw [reflect_eq_vadd_homotopyClass D hu, conleyZehnderIndex_vadd, conleyZehnderIndex_vadd,
    conleyZehnderIndex_homotopyClass, conleyZehnderIndex_homotopyClass,
    hu.conleyZehnderIndex_comp_prodMap_neg h hΦ hΦσ hΦ₀ hΦ' hΦ'σ hΦ'Φ, map_neg, Int.cast_neg]
  ring

end ConleyZehnder

end RawCap

/-! ### Reflecting cap classes -/

namespace SphericalCapClass

open AlgebraicTopology

section Topological

variable {X : Type} [TopologicalSpace X] {x : X} {γ : Ω X x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

/-- The **reflection** of cap classes of `γ` to cap classes of the reversed loop `γ.symm`, computed
on representatives by `TauCeti.Floer.RawCap.reflect`. It is well defined because reflection
reverses glued spheres, and the reverse of a sphere with zero area and first Chern number has zero
area and first Chern number. -/
def reflect : SphericalCapClass ω c γ → SphericalCapClass ω c γ.symm :=
  Quotient.map' RawCap.reflect fun _ D' ⟨k, hk⟩ ↦
    ⟨-k, by simp only [← hk, AddSubgroup.vadd_def, AddSubgroup.coe_neg, RawCap.reflect_vadd]⟩

/-- The reflection of the cap class of a raw cap is the cap class of the reflected raw cap. -/
@[simp]
theorem reflect_mk (D : RawCap γ) : reflect (mk ω c D) = mk ω c D.reflect := by
  rw [mk_def, mk_def, reflect, Quotient.map'_mk'']

/-- Reflection is natural for gluing a homotopy of loops `u` to a cap class: the reflected glued
cap class is the reflected cap class glued to `u` with every loop reversed. -/
@[simp]
theorem reflect_glue {γ₁ γ₂ : Ω X x} (u : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (q : SphericalCapClass ω c γ₂) :
    reflect (glue u q) = glue (u.map ⟨Path.symm, Path.continuous_symm⟩) (reflect q) := by
  induction q using induction_on with
  | h D => rw [glue_mk, reflect_mk, reflect_mk, glue_mk, RawCap.reflect_comp]

/-- **Reflection negates the class by which two cap classes differ.** -/
@[simp]
theorem reflect_vsub_reflect (q' q : SphericalCapClass ω c γ) :
    reflect q' -ᵥ reflect q = -(q' -ᵥ q) := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D => rw [reflect_mk, reflect_mk, mk_vsub_mk, mk_vsub_mk, RawCap.reflect_vsub_reflect, map_neg]

/-- **Reflection reverses recapping.** Recapping a cap class by a class `B` of the period group and
reflecting recaps the reflected cap class by `-B`. -/
@[simp]
theorem reflect_vadd [PathConnectedSpace X] (B : SphericalPeriodGroup ω c)
    (q : SphericalCapClass ω c γ) : reflect (B +ᵥ q) = -B +ᵥ reflect q := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x B
  induction q using induction_on with
  | h D => rw [ofHomotopyGroup_vadd_mk, reflect_mk, reflect_mk, ← map_neg,
      ofHomotopyGroup_vadd_mk, RawCap.reflect_vadd]

/-- **Reflection of cap classes is a bijection.** When `γ` is not contractible, neither is
`γ.symm`, and both sets of cap classes are empty. -/
theorem reflect_bijective :
    Function.Bijective (reflect : SphericalCapClass ω c γ → SphericalCapClass ω c γ.symm) :=
  bijective_of_vsub reflect_mk RawCap.reflect_bijective.2 (φ := Neg.neg) (fun _ ↦ neg_eq_zero.1)
    reflect_vsub_reflect

/-- **Reflection of cap classes is an involution.** Reflecting a cap class twice gives back the cap
class, read as a cap class of `γ.symm.symm`, which is `γ` only up to `Path.symm_symm`. -/
@[simp]
theorem reflect_reflect (q : SphericalCapClass ω c γ) :
    reflect (reflect q) =
      glue (eqToHom (congrArg FundamentalGroupoid.mk (Path.symm_symm γ))) q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, reflect_mk, glue_mk, RawCap.reflect_reflect]

end Topological

section Action

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M] {x : M} {γ : Ω M x}
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **Reflection negates the capped action of cap classes.** For a one-periodic Hamiltonian `Ham`,
the capped action of the reflected cap class of the reversed loop `γ.symm`, for the reflected
Hamiltonian `Ham∨_t = -Ham_{-t}`, is minus the capped action of the cap class. -/
theorem action_reflect (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    {Ham : ℝ → M → ℝ} (hHam : ∀ t y, Ham (t + 1) y = Ham t y) (h : ∃ u, IsSmoothBasedCap I γ u)
    (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω (fun t y ↦ -Ham (-t) y) h' (reflect q) = -action hσ hdσ hω Ham h q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, action_mk, action_mk, RawCap.action_reflect hσ hdσ hHam h h']

/-- **Reflection negates the area of cap classes.** The area of the reflected cap class of the
reversed loop `γ.symm` is minus the area of the cap class. -/
theorem area_reflect (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (h : ∃ u, IsSmoothBasedCap I γ u) (h' : ∃ u, IsSmoothBasedCap I γ.symm u)
    (q : SphericalCapClass ω c γ) : area hσ hdσ hω h' (reflect q) = -area hσ hdσ hω h q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, area_mk, area_mk, RawCap.area_reflect hσ hdσ h h']

end Action

section ConleyZehnder

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M} {x : M} {γ : Ω M x}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
  {Φ' : ∀ t, TangentSpace I (γ.symm 0) ≃L[ℝ] TangentSpace I (γ.symm t)}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  (h : σ.IsNondegenerate) (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
  (hcap : ∃ u, IsSmoothBasedCap I γ u) (hcap' : ∃ u, IsSmoothBasedCap I γ.symm u)
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
    (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
  (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ.symm 0) ↦
    (⟨γ.symm q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
  (hΦ'σ : ∀ t u v, σ.eval₂ (γ.symm t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ.symm 0) u v)

/-- **The reflection identity for cap classes.** With `Φ` and `Φ'` as in
`TauCeti.Floer.RawCap.conleyZehnderIndex_reflect`, the Conley–Zehnder index of `Φ'` on the
reflected cap class is minus the index of `Φ` on the cap class. -/
theorem conleyZehnderIndex_reflect (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (q : SphericalCapClass ω c γ) :
    conleyZehnderIndex h hc hcap' hΦ' hΦ'σ (reflect q) =
      -conleyZehnderIndex h hc hcap hΦ hΦσ q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, conleyZehnderIndex_mk, conleyZehnderIndex_mk,
      RawCap.conleyZehnderIndex_reflect h hcap hcap' hΦ hΦσ hΦ₀ hΦ' hΦ'σ hΦ'Φ]

/-- **The gradings of reflected cap classes are opposite.** If moreover `Φ(1)` fixes no nonzero
vector, as at a nondegenerate one-periodic orbit, the grading of the reflected cap class for `Φ'`
is minus the grading of the cap class for `Φ`: `μ_{H∨}(q∨) = -μ_H(q)`. -/
theorem grading_reflect (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (q : SphericalCapClass ω c γ) :
    grading h hc hcap' hΦ' hΦ'σ (reflect q) = -grading h hc hcap hΦ hΦσ q := by
  obtain ⟨k, hk⟩ := exists_int_conleyZehnderIndex_eq h hc hcap hΦ hΦσ hΦ₀ hΦ₁ q
  rw [grading_def, grading_def, conleyZehnderIndex_reflect h hc hcap hcap' hΦ hΦσ hΦ' hΦ'σ hΦ₀ hΦ'Φ,
    hk, ← Int.cast_neg, round_intCast, round_intCast]

end ConleyZehnder

end SphericalCapClass

end TauCeti.Floer
