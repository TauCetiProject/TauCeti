/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Geometry.Lie.Subgroup.Units
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Algebra.Group.Units.Prod

/-!
# The differential of a continuous real character of a subgroup of units

Let `R` be a finite-dimensional normed `ℝ`-algebra, `G` a subgroup of its units, and
`𝔤 = {x | ∀ t, exp (t x) ∈ G}` the Lie algebra of `G` (`Subgroup.linearLieSubalgebra`). A continuous
homomorphism `χ : G → ℝ`, written multiplicatively as `χ : G →ₜ* Multiplicative ℝ`, has a
differential: the map `dχ : 𝔤 → ℝ`, `x ↦ χ (exp x)`, is `ℝ`-linear
(`ContinuousMonoidHom.linearLieDifferential`). No closedness of `G` is needed.

Homogeneity holds because `t ↦ χ (exp (t x))` is a continuous additive map `ℝ → ℝ`. Additivity
comes from the graph of `χ`: the pairs `(g, e ^ χ g)` form a subgroup of the units of `R × ℝ`, whose
Lie algebra consists of the pairs `(x, χ (exp x))` with `x ∈ 𝔤`. A Lie algebra of a subgroup of
units is closed under addition (`Subgroup.mem_linearLieSubalgebra_iff`), so
`χ (exp (x + y)) = χ (exp x) + χ (exp y)`.

On a matrix group with a polar decomposition `G = K exp 𝔭`, a continuous character is trivial on the
compact `K`, so it is determined by the linear form `dχ` on `𝔭`.

## Main definitions

* `ContinuousMonoidHom.linearLieDifferential`: the differential `dχ : 𝔤 →ₗ[ℝ] ℝ`.

## Main results

* `ContinuousMonoidHom.toAdd_apply_expUnit`: `χ (exp x) = dχ x` for `x ∈ 𝔤`.
-/

public section

noncomputable section

open NormedSpace

namespace ContinuousMonoidHom

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

local instance completeSpaceOfFiniteDimensional : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {G : Subgroup Rˣ} (χ : G →ₜ* Multiplicative ℝ)

/-- Along the line through `x ∈ 𝔤`, the character is linear in the parameter. -/
private theorem toAdd_apply_expUnit_smul {x : R} (hx : x ∈ G.linearLieAlgebra) (t : ℝ) :
    Multiplicative.toAdd (χ ⟨TauCeti.expUnit (t • x), Subgroup.mem_linearLieAlgebra_iff.1 hx t⟩) =
      t * Multiplicative.toAdd
        (χ ⟨TauCeti.expUnit x, Subgroup.expUnit_mem_of_mem_linearLieAlgebra hx⟩) := by
  have hx := Subgroup.mem_linearLieAlgebra_iff.1 hx
  -- `f s = χ (exp (s x))`, the character along the one-parameter subgroup through `x`.
  let f : ℝ →+ ℝ := AddMonoidHom.toMultiplicative.symm ((χ : G →* Multiplicative ℝ).comp
    ((TauCeti.expUnitHom x : Multiplicative ℝ →* Rˣ).codRestrict G fun s ↦ by
      rw [MonoidHom.coe_ofClass, ← ofAdd_toAdd s, TauCeti.expUnitHom_apply]
      exact hx _))
  have hf_apply (s : ℝ) : f s = Multiplicative.toAdd (χ ⟨TauCeti.expUnit (s • x), hx s⟩) := by
    simp only [f, AddMonoidHom.toMultiplicative_symm_apply_apply, MonoidHom.comp_apply,
      MonoidHom.codRestrict_apply, MonoidHom.coe_ofClass, TauCeti.expUnitHom_apply]
  have hf : Continuous f := by
    refine (continuous_congr hf_apply).2 (continuous_toAdd.comp (χ.continuous.comp ?_))
    exact (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)).subtype_mk _
  have h := map_real_smul f hf t 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, hf_apply, hf_apply] at h
  simpa only [one_smul] using h

/-- The graph `g ↦ (g, e ^ χ g)` of `χ`, as a homomorphism into the units of `R × ℝ`. -/
private def graph : G →* (R × ℝ)ˣ :=
  (MulEquiv.prodUnits.symm : Rˣ × ℝˣ ≃* (R × ℝ)ˣ).toMonoidHom.comp
    (G.subtype.prod ((TauCeti.expUnitHom (1 : ℝ) : Multiplicative ℝ →* ℝˣ).comp
      (χ : G →* Multiplicative ℝ)))

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
private theorem coe_graph_apply (g : G) :
    (graph χ g : R × ℝ) = (((g : Rˣ) : R), Real.exp (Multiplicative.toAdd (χ g))) := by
  rw [graph, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.val_prodUnits_symm_apply,
    MonoidHom.prod_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, ← ofAdd_toAdd (χ g), TauCeti.coe_expUnitHom_real, mul_one, toAdd_ofAdd]

/-- The Lie algebra of the graph of `χ` consists of the pairs `(x, χ (exp x))` with `x ∈ 𝔤`. -/
private theorem mem_linearLieAlgebra_range_graph_iff {z : R} {b : ℝ} :
    (z, b) ∈ (graph χ).range.linearLieAlgebra ↔
      ∃ hz : z ∈ G.linearLieAlgebra,
        Multiplicative.toAdd
          (χ ⟨TauCeti.expUnit z, Subgroup.expUnit_mem_of_mem_linearLieAlgebra hz⟩) = b := by
  have hexp (t : ℝ) : ((TauCeti.expUnit (t • (z, b)) : (R × ℝ)ˣ) : R × ℝ) =
      (NormedSpace.exp (t • z), Real.exp (t * b)) := by
    rw [TauCeti.expUnit_coe, Real.exp_eq_exp_ℝ, ← smul_eq_mul]
    exact Prod.ext (by simp) (by simp)
  constructor
  · intro h
    have hmem (t : ℝ) : ∃ g : G, ((g : Rˣ) : R) = NormedSpace.exp (t • z) ∧
        Real.exp (Multiplicative.toAdd (χ g)) = Real.exp (t * b) := by
      obtain ⟨g, hg⟩ := Subgroup.mem_linearLieAlgebra_iff.1 h t
      have hg' := congrArg (fun u : (R × ℝ)ˣ ↦ (u : R × ℝ)) hg
      simp only [coe_graph_apply, hexp, Prod.mk.injEq] at hg'
      exact ⟨g, hg'⟩
    have hz : z ∈ G.linearLieAlgebra := Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦ by
      obtain ⟨g, hg, -⟩ := hmem t
      have : (g : Rˣ) = TauCeti.expUnit (t • z) := Units.ext (by rw [hg, TauCeti.expUnit_coe])
      exact this ▸ g.property
    refine ⟨hz, ?_⟩
    obtain ⟨g, hg, hb⟩ := hmem 1
    have : g = ⟨TauCeti.expUnit z, Subgroup.expUnit_mem_of_mem_linearLieAlgebra hz⟩ :=
      Subtype.ext (Units.ext (by rw [hg, one_smul, TauCeti.expUnit_coe]))
    rw [← this, ← one_mul b]
    exact Real.exp_injective hb
  · rintro ⟨hz, rfl⟩
    refine Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦
      ⟨⟨TauCeti.expUnit (t • z), Subgroup.mem_linearLieAlgebra_iff.1 hz t⟩, Units.ext ?_⟩
    rw [coe_graph_apply, hexp, toAdd_apply_expUnit_smul χ hz t, TauCeti.expUnit_coe]

/-- The **differential** `dχ : 𝔤 → ℝ` of a continuous homomorphism `χ` from a subgroup `G` of the
units of a finite-dimensional normed `ℝ`-algebra to the additive group of `ℝ`: the linear map
`x ↦ χ (exp x)` on the Lie algebra `𝔤` of `G`. -/
def linearLieDifferential : G.linearLieSubalgebra →ₗ[ℝ] ℝ where
  toFun x := Multiplicative.toAdd
    (χ ⟨TauCeti.expUnit x, Subgroup.expUnit_mem_of_mem_linearLieAlgebra
      (Subgroup.mem_linearLieSubalgebra_iff.1 x.property)⟩)
  map_add' x y := by
    have hx := Subgroup.mem_linearLieSubalgebra_iff.1 x.property
    have hy := Subgroup.mem_linearLieSubalgebra_iff.1 y.property
    have hx' := (mem_linearLieAlgebra_range_graph_iff χ).2 ⟨hx, rfl⟩
    have hy' := (mem_linearLieAlgebra_range_graph_iff χ).2 ⟨hy, rfl⟩
    have h := Subgroup.mem_linearLieSubalgebra_iff.1 (add_mem
      (Subgroup.mem_linearLieSubalgebra_iff.2 hx') (Subgroup.mem_linearLieSubalgebra_iff.2 hy'))
    rw [Prod.mk_add_mk] at h
    exact ((mem_linearLieAlgebra_range_graph_iff χ).1 h).2
  map_smul' c x :=
    toAdd_apply_expUnit_smul χ (Subgroup.mem_linearLieSubalgebra_iff.1 x.property) c

/-- The differential of `χ` at `x ∈ 𝔤` is the value of `χ` at `exp x`. -/
theorem toAdd_apply_expUnit {x : R} (hx : x ∈ G.linearLieAlgebra) (hx' : TauCeti.expUnit x ∈ G) :
    Multiplicative.toAdd (χ ⟨TauCeti.expUnit x, hx'⟩) =
      χ.linearLieDifferential ⟨x, Subgroup.mem_linearLieSubalgebra_iff.2 hx⟩ :=
  (rfl)

end ContinuousMonoidHom
