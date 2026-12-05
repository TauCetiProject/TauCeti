/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.NumberTheory.NumberField.CMField.PELData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# Polarized period maps and their lattices over groups of torsion classes

Let `E` be a CM field with ring of integers `𝓞_E`, finite adeles `𝔸_f`, integral finite adeles
`Ô` and standard additive character `ψ_f` of `𝔸_f`, let `Φ` be a CM type of `E` with a base
embedding `φ₀`, and let `D` be PEL data of rank `n` (`TauCeti.PELData`), with its element `ξ` and
its subgroups `Λ ⊆ T` of `T_n = (𝔸_f/Ô)ⁿ`. The space `(E ⊗ ℝ)ⁿ` is written in the coordinates
`Φ → n → ℂ`, in which `Eⁿ` sits diagonally (`TauCeti.CMType.vecEmbedding`). For
`g ∈ GL_n(𝔸_f)` and `y ∈ Eⁿ`, `[y]_g ∈ T_n` is the class of `g⁻¹ y`
(`Matrix.GeneralLinearGroup.torsionClass`).

A *polarized period map* for `g` and a complex matrix `ℓ` (`TauCeti.PolarizedPeriodMap`) consists
of a matrix `β_Y ∈ M_n(E)` for which `g` is a frame (`TauCeti.IsFrameFor`), a period map
`Q : (E ⊗ ℝ)ⁿ → V` for `ℓ` onto a complex normed space `V` (`TauCeti.CMType.IsPeriodMap`), and a
continuous form `B` on `V`, real linear in the first and complex linear in the second variable,
with symmetric real part and positive Riemann form `E_B`
(`ContinuousLinearMap.HasPositiveRiemannForm`), such that
`E_B (Q y, Q z) = Tr_{E/ℚ} (ξ zᴴ β_Y y)` for `y, z ∈ Eⁿ`. As `Eⁿ` spans `(E ⊗ ℝ)ⁿ` over `ℝ`
(`TauCeti.CMType.span_range_vecEmbedding`) and `E_B` is real bilinear, this determines `E_B` on
`V`, as the real bilinear extension of the trace form, which is the form
`Σ_{φ ∈ Φ} 2 Re (φ(ξ) φ(z)ᴴ φ(β_Y) φ(y))` on `(E ⊗ ℝ)ⁿ` (this last description is not
formalized here).

For a subgroup `S ⊆ T_n` let `Λ_S = Q {y ∈ Eⁿ : [y]_g ∈ S}`
(`TauCeti.PolarizedPeriodMap.latticeOver`); `Λ_0` is the *period lattice*. Then:

* `[Λ_{S'} : Λ_S] = [S' : S]`, as `y ↦ [y]_g` is onto `T_n`;
* on rational vectors `E_B (Q a, Q b)` is an integer exactly when `ψ_f (ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = 1`,
  since `g* β_Y g = ε·1` with `ε ∈ Ô_ℚ^×` and `ψ_f (ξ x) = exp (2πi Tr_{E/ℚ} (ξ x))` on `E`, while
  units of `Ô_ℚ` do not change the kernel of `ψ_f`;
* so if `S'` is the annihilator of `S` for the pairing `(y, w) ↦ ψ_f (ξ wᴴ y)`, the vectors of
  `Λ_{T_n}` in the dual of `Λ_S` for `E_B` form `Λ_{S'}`. The pairing at an adelic `w` with class
  in `S` is reached from rational `w = g⁻¹ b` by density, as the condition is closed
  (`Matrix.GeneralLinearGroup.mem_of_forall_torsionClass_mem`);
* the dual of `Λ_0` is `Λ_T` (`T` is the annihilator of `0`), and `Λ_Λ` is its own dual (`Λ` is its
  own annihilator);
* for `S ⊆ T` the lattice `Λ_S` is a full lattice in `V`: it spans, as `Λ_0` does, and it is
  discrete, as it lies in the dual of `Λ_0` for the nondegenerate form `E_B`. In particular
  `Λ_0` and `Λ_Λ` are full lattices, and `#T · Λ_T ⊆ Λ_0`.

## Main definitions

* `TauCeti.PolarizedPeriodMap D g ℓ V`: polarized period maps for `g` and `ℓ` onto `V`.
* `TauCeti.PolarizedPeriodMap.periodPoint`: the map `y ↦ Q y` from `Eⁿ` to `V`.
* `TauCeti.PolarizedPeriodMap.latticeOver`: the lattice `Λ_S` over a subgroup `S ⊆ T_n`.
* `TauCeti.PolarizedPeriodMap.periodLattice`: the period lattice `Λ_0`.

## Main results

* `TauCeti.PolarizedPeriodMap.relIndex_latticeOver`: `[Λ_{S'} : Λ_S] = [S' : S]`.
* `TauCeti.PolarizedPeriodMap.exists_riemannForm_eq_intCast_iff`: `E_B (Q a, Q b) ∈ ℤ` exactly when
  `ψ_f (ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = 1`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_latticeOver_inf_latticeOver_top`: the vectors of
  `Λ_{T_n}` in the dual of `Λ_S` form `Λ_{S'}`, for `S'` the annihilator of `S`;
  `TauCeti.PolarizedPeriodMap.dualSubmodule_latticeOver`: the dual of `Λ_S` is `Λ_{S'}`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_periodLattice`: the dual of `Λ_0` is `Λ_T`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_latticeOver_lagrangian`: `Λ_Λ` is its own dual.
* `TauCeti.PolarizedPeriodMap.discreteTopology_latticeOver`,
  `TauCeti.PolarizedPeriodMap.isZLattice_latticeOver`: for `S ⊆ T`, `Λ_S` is a full lattice.
* `TauCeti.PolarizedPeriodMap.natCard_nsmul_mem_periodLattice`: `#S · Λ_S ⊆ Λ_0`; in particular
  `#T · Λ_T ⊆ Λ_0`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/ThetaModuli/PELThetaTori.lean`
  (`New.ThetaTori.PeriodMap`, `New.Variety.polarisationForm`,
  `New.Variety.fourierChar_polarisationForm`,
  `New.ThetaTori.PeriodMap.latticeOver`, `New.ThetaTori.PeriodMap.relIndex_latticeOver`,
  `New.ThetaTori.PeriodMap.dualLattice_inf_latticeOver_top`,
  `New.ThetaTori.PeriodMap.dualLattice_le_latticeOver_top`,
  `New.ThetaTori.PeriodMap.dualLattice_periodLattice`,
  `New.ThetaTori.PeriodMap.card_nsmul_mem_periodLattice`); Apache 2.0, Copyright 2026 Anthropic,
  PBC. The definitions follow those declarations, with the rank given by a finite index type, the
  coordinates `Φ → n → ℂ` in place of the infinite places, and the polarization stated on `Eⁿ`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A **polarized period map** for `g ∈ GL_n(𝔸_f)` and a complex matrix `ℓ`, for PEL data `D`
with element `ξ`: a matrix `β_Y ∈ M_n(E)` (`formMatrix`) for which `g` is a frame, a period map
`Q : (E ⊗ ℝ)ⁿ → V` for `ℓ` (`periodMap`, on the coordinates `Φ → n → ℂ` of `(E ⊗ ℝ)ⁿ`), and a
continuous form `B` on `V` (`form`), real linear in the first and complex linear in the second
variable, whose real part is symmetric and whose Riemann form `E_B` is positive, with
`E_B (Q y, Q z) = Tr_{E/ℚ} (ξ zᴴ β_Y y)` for `y, z ∈ Eⁿ`. Since `Eⁿ` spans `(E ⊗ ℝ)ⁿ` over `ℝ`,
this last condition determines `E_B`. -/
structure PolarizedPeriodMap (D : PELData E Φ φ₀ n) (g : GL n 𝔸ᶠ[E]) (ℓ : Matrix n n ℂ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  /-- The matrix `β_Y` over `E` of the polarization. -/
  formMatrix : Matrix n n E
  /-- `g` is a frame for `β_Y`. -/
  isFrameFor : IsFrameFor E formMatrix g
  /-- The period map `Q`, a real linear isomorphism from `(E ⊗ ℝ)ⁿ` onto `V`. -/
  periodMap : (Φ → n → ℂ) ≃ₗ[ℝ] V
  /-- `Q` is a period map for `ℓ`. -/
  isPeriodMap : Φ.IsPeriodMap φ₀ ℓ periodMap
  /-- The form `B`, real linear in the first and complex linear in the second variable. -/
  form : V →L[ℝ] V →L[ℂ] ℂ
  /-- The real part of `B` is symmetric. -/
  re_form_comm (u v : V) : (form u v).re = (form v u).re
  /-- The Riemann form of `B` is positive. -/
  hasPositiveRiemannForm : form.HasPositiveRiemannForm
  /-- Through `Q`, the Riemann form of `B` is `Tr_{E/ℚ} (ξ zᴴ β_Y y)` on `Eⁿ`. -/
  riemannForm_periodMap_vecEmbedding (y z : n → E) :
    form.riemannForm (periodMap (Φ.vecEmbedding y)) (periodMap (Φ.vecEmbedding z)) =
      Algebra.trace ℚ E (D.xi * (star z ⬝ᵥ formMatrix *ᵥ y))

namespace PolarizedPeriodMap

variable {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]} {ℓ : Matrix n n ℂ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] (x : PolarizedPeriodMap D g ℓ V)

/-! ### Period points and the lattices over groups of torsion classes -/

/-- The **period point** `Q y ∈ V` of `y ∈ Eⁿ`: the image of `y` under the period map. -/
def periodPoint : (n → E) →+ V :=
  x.periodMap.toLinearMap.toAddMonoidHom.comp Φ.vecEmbedding

theorem periodPoint_apply (y : n → E) : x.periodPoint y = x.periodMap (Φ.vecEmbedding y) :=
  (rfl)

/-- Distinct vectors of `Eⁿ` have distinct period points. -/
theorem periodPoint_injective : Function.Injective x.periodPoint :=
  x.periodMap.injective.comp (CMType.vecEmbedding_injective Φ)

/-- The **lattice over** a subgroup `S ⊆ T_n`: the image `Λ_S` under the period map of the vectors
`y ∈ Eⁿ` whose torsion class `[y]_g` lies in `S`. -/
def latticeOver (S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)) : Submodule ℤ V :=
  AddSubgroup.toIntSubmodule ((S.comap g.torsionClass.toAddMonoidHom).map x.periodPoint)

/-- The **period lattice** `Λ_0`: the image under the period map of `Eⁿ ∩ g Ôⁿ`. -/
abbrev periodLattice : Submodule ℤ V :=
  x.latticeOver ⊥

variable {x} {S S' : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}

/-- A vector of `V` lies in `Λ_S` exactly when it is `Q y` for some `y ∈ Eⁿ` with `[y]_g ∈ S`. -/
theorem mem_latticeOver {u : V} :
    u ∈ x.latticeOver S ↔ ∃ y, g.torsionClass y ∈ S ∧ x.periodPoint y = u := by
  rw [← SetLike.mem_coe, latticeOver, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe,
    AddSubgroup.mem_map]
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe]

/-- The period point `Q y` lies in `Λ_S` exactly when `[y]_g ∈ S`. -/
@[simp]
theorem periodPoint_mem_latticeOver {y : n → E} :
    x.periodPoint y ∈ x.latticeOver S ↔ g.torsionClass y ∈ S :=
  ⟨fun h ↦ let ⟨_, hy', h⟩ := mem_latticeOver.mp h; x.periodPoint_injective h ▸ hy',
    fun h ↦ mem_latticeOver.mpr ⟨y, h, rfl⟩⟩

variable (x) in
/-- `Λ_S` grows with `S`. -/
theorem latticeOver_mono : Monotone x.latticeOver :=
  fun _ _ h _ hu ↦ let ⟨y, hy, hyu⟩ := mem_latticeOver.mp hu; mem_latticeOver.mpr ⟨y, h hy, hyu⟩

variable (x S) in
/-- As an additive subgroup, `Λ_S` is the image under `y ↦ Q y` of the `y` with `[y]_g ∈ S`. -/
theorem toAddSubgroup_latticeOver :
    (x.latticeOver S).toAddSubgroup = (S.comap g.torsionClass.toAddMonoidHom).map x.periodPoint :=
  AddSubgroup.toIntSubmodule_toAddSubgroup _

variable (x S S') in
/-- **Indices of the lattices over torsion classes**: `[Λ_{S'} : Λ_S] = [S' : S]`, since
`y ↦ [y]_g` maps `Eⁿ` onto `T_n` and `Q` is injective on `Eⁿ`. -/
theorem relIndex_latticeOver :
    (x.latticeOver S).toAddSubgroup.relIndex (x.latticeOver S').toAddSubgroup = S.relIndex S' := by
  rw [toAddSubgroup_latticeOver, toAddSubgroup_latticeOver,
    AddSubgroup.relIndex_map_map_of_injective _ _ x.periodPoint_injective,
    AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self_of_surjective g.torsionClass_surjective]

/-! ### Integrality of the Riemann form and duality -/

variable (x) in
/-- **Integrality of the Riemann form on rational vectors.** For `a, b ∈ Eⁿ`, `E_B (Q a, Q b)` is
an integer exactly when `ψ_f (ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = 1`: with `g* β_Y g = ε·1`, the value
`exp (2πi E_B (Q a, Q b))` is `ψ_f (ε ξ (g⁻¹ b)ᴴ (g⁻¹ a))`, and the unit `ε ∈ Ô_ℚ^×` does not change
the kernel of `ψ_f`. -/
theorem exists_riemannForm_eq_intCast_iff (a b : n → E) :
    (∃ k : ℤ, x.form.riemannForm (x.periodPoint a) (x.periodPoint b) = k) ↔
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi *
        (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) ⬝ᵥ
          (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i))) = 1 := by
  obtain ⟨ε, hε⟩ := x.isFrameFor.exists_algebraMap_star_dotProduct_mulVec
  have h : finiteAdeleAddChar E (zhatUnitsMap E ε * (algebraMap E 𝔸ᶠ[E] D.xi *
      (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) ⬝ᵥ
        (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i)))) =
      Real.fourierChar (x.form.riemannForm (x.periodPoint a) (x.periodPoint b)) := by
    calc _ = finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (D.xi * (star b ⬝ᵥ x.formMatrix *ᵥ a))) := by
          rw [mul_left_comm, ← hε, ← map_mul]
      _ = _ := by
          rw [finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply, periodPoint_apply,
            periodPoint_apply, x.riemannForm_periodMap_vecEmbedding]
  rw [← finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff ε, h, Real.fourierChar_eq_one_iff]

variable (x) in
/-- **Duality of the lattices over torsion classes.** Let `S'` be the annihilator of `S` for the
pairing `(y, w) ↦ ψ_f (ξ wᴴ y)` on `𝔸_fⁿ`, read on classes. Then the vectors of `Λ_{T_n}` in the
dual of `Λ_S` for the Riemann form of `B` are exactly those of `Λ_{S'}`. -/
theorem dualSubmodule_latticeOver_inf_latticeOver_top
    (hS' : ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ S' ↔ ∀ z : n → 𝔸ᶠ[E],
      Submodule.Quotient.mk ∘ z ∈ S →
        finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y)) = 1) :
    x.form.riemannForm.dualSubmodule (x.latticeOver S) ⊓ x.latticeOver ⊤ = x.latticeOver S' := by
  ext u
  rw [Submodule.mem_inf, LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · rintro ⟨hu, hutop⟩
    obtain ⟨a, -, rfl⟩ := mem_latticeOver.mp hutop
    rw [periodPoint_mem_latticeOver, Matrix.GeneralLinearGroup.torsionClass_eq_mk_comp, hS']
    intro z hz
    -- the pairing condition is closed in `z`, so it suffices to test rational `z = g⁻¹ b`
    refine Matrix.GeneralLinearGroup.mem_of_forall_torsionClass_mem g
      (P := {z | finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ
        (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i))) = 1})
      (isClosed_eq (by fun_prop) continuous_const) (fun b hb ↦ ?_) hz
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hu _ (periodPoint_mem_latticeOver.mpr hb))
    exact (x.exists_riemannForm_eq_intCast_iff a b).mp ⟨k, hk.symm⟩
  · intro hu
    obtain ⟨a, ha, rfl⟩ := mem_latticeOver.mp hu
    refine ⟨fun l hl ↦ ?_, periodPoint_mem_latticeOver.mpr (AddSubgroup.mem_top _)⟩
    obtain ⟨b, hb, rfl⟩ := mem_latticeOver.mp hl
    rw [Matrix.GeneralLinearGroup.torsionClass_eq_mk_comp] at ha hb
    obtain ⟨k, hk⟩ := (x.exists_riemannForm_eq_intCast_iff a b).mpr ((hS' _).mp ha _ hb)
    exact Submodule.mem_one.mpr ⟨k, hk.symm⟩

variable (x) in
/-- The vectors of `Λ_{T_n}` in the dual of the period lattice `Λ_0` form `Λ_T`, as `T` is the
annihilator of `0`. -/
theorem dualSubmodule_periodLattice_inf_latticeOver_top :
    x.form.riemannForm.dualSubmodule x.periodLattice ⊓ x.latticeOver ⊤ =
      x.latticeOver D.dualTorsion :=
  x.dualSubmodule_latticeOver_inf_latticeOver_top fun y ↦ (D.mem_dualTorsion_iff y).trans
    (forall_congr' fun _ ↦ imp_congr_left (AddSubgroup.mem_bot.trans mk_comp_eq_zero_iff).symm)

variable (x) in
/-- Every lattice over a subgroup of `T` lies in the dual of the period lattice. -/
theorem latticeOver_le_dualSubmodule_periodLattice (hS : S ≤ D.dualTorsion) :
    x.latticeOver S ≤ x.form.riemannForm.dualSubmodule x.periodLattice :=
  (x.latticeOver_mono hS).trans (x.dualSubmodule_periodLattice_inf_latticeOver_top.ge.trans
    inf_le_left)

/-! ### Full lattices -/

variable (x) in
/-- The period lattice spans `V` over `ℝ`: every vector of `Eⁿ` has a nonzero integer multiple in
`Eⁿ ∩ g Ôⁿ`, and `Eⁿ` spans `(E ⊗ ℝ)ⁿ`. -/
theorem span_periodLattice : Submodule.span ℝ (x.periodLattice : Set V) = ⊤ := by
  have hrange : Set.range (Φ.vecEmbedding : (n → E) → Φ → n → ℂ) ⊆
      (Submodule.span ℝ (Φ.vecEmbedding '' (g.frameLattice : Set (n → E))) : Set (Φ → n → ℂ)) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨m, hm0, hm⟩ := Submodule.exists_zsmul_mem_of_mem_span
      (g.span_frameLattice_eq_top ▸ Submodule.mem_top :
        y ∈ Submodule.span E (g.frameLattice : Set (n → E)))
    have hy : Φ.vecEmbedding y = (m : ℝ)⁻¹ • Φ.vecEmbedding (m • y) := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ (Int.cast_ne_zero.mpr hm0)]
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hm, rfl⟩)
  have hset : (x.periodLattice : Set V) =
      x.periodMap '' (Φ.vecEmbedding '' (g.frameLattice : Set (n → E))) := by
    ext u
    simp [mem_latticeOver, periodPoint_apply, Matrix.GeneralLinearGroup.torsionClass_eq_zero_iff]
  have htop : Submodule.span ℝ (Φ.vecEmbedding '' (g.frameLattice : Set (n → E))) = ⊤ := by
    rw [eq_top_iff, ← Φ.span_range_vecEmbedding]
    exact Submodule.span_le.mpr hrange
  rw [hset, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, htop, Submodule.map_top,
    LinearEquiv.range]

variable (x) in
/-- For `S ⊆ T` the lattice `Λ_S` is discrete: it lies in the dual of the period lattice, which is
discrete as the period lattice spans `V` and the Riemann form of `B` is nondegenerate. -/
theorem discreteTopology_latticeOver (hS : S ≤ D.dualTorsion) :
    DiscreteTopology (x.latticeOver S) := by
  have := x.periodMap.finiteDimensional
  exact DiscreteTopology.of_subset (x.form.riemannForm.discreteTopology_dualSubmodule_of_span_eq_top
    x.hasPositiveRiemannForm.nondegenerate _ x.span_periodLattice)
    (x.latticeOver_le_dualSubmodule_periodLattice hS)

variable (x) in
/-- For `S ⊆ T` the lattice `Λ_S` is a full lattice in `V`; in particular so are the period
lattice `Λ_0` and the lattice `Λ_Λ` over the Lagrangian. -/
theorem isZLattice_latticeOver (hS : S ≤ D.dualTorsion) :
    haveI := x.discreteTopology_latticeOver hS
    IsZLattice ℝ (x.latticeOver S) :=
  haveI := x.discreteTopology_latticeOver hS
  ⟨eq_top_iff.mpr (x.span_periodLattice.ge.trans (Submodule.span_mono (x.latticeOver_mono bot_le)))⟩

variable (x) in
/-- Every vector of the dual of the period lattice is rational: some `N ≠ 0`, the index of `Λ_0`
in its dual, multiplies the dual into `Λ_0`. -/
theorem dualSubmodule_periodLattice_le_latticeOver_top :
    x.form.riemannForm.dualSubmodule x.periodLattice ≤ x.latticeOver ⊤ := by
  have := x.periodMap.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  have hN := x.form.riemannForm.relIndex_dualSubmodule_ne_zero
    x.hasPositiveRiemannForm.nondegenerate _ (x.latticeOver_le_dualSubmodule_periodLattice bot_le)
  intro u hu
  obtain ⟨y, -, hy⟩ := mem_latticeOver.mp (x.periodLattice.toAddSubgroup.nsmul_relIndex_mem
    (K := (x.form.riemannForm.dualSubmodule x.periodLattice).toAddSubgroup) hu)
  set N := x.periodLattice.toAddSubgroup.relIndex
    (x.form.riemannForm.dualSubmodule x.periodLattice).toAddSubgroup
  refine mem_latticeOver.mpr ⟨(N : E)⁻¹ • y, AddSubgroup.mem_top _, ?_⟩
  -- `N • Q (N⁻¹ y) = Q y = N • u`
  have hNy : N • ((N : E)⁻¹ • y) = y := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN)]
  refine smul_right_injective V (Nat.cast_ne_zero.mpr hN : (N : ℝ) ≠ 0) ?_
  simp only [Nat.cast_smul_eq_nsmul, ← map_nsmul, hNy, hy]

variable (x) in
/-- **The dual of the period lattice** `Λ_0` for the Riemann form of `B` is the lattice `Λ_T` over
`T`, the annihilator of `0`. -/
theorem dualSubmodule_periodLattice :
    x.form.riemannForm.dualSubmodule x.periodLattice = x.latticeOver D.dualTorsion := by
  rw [← inf_of_le_left x.dualSubmodule_periodLattice_le_latticeOver_top,
    x.dualSubmodule_periodLattice_inf_latticeOver_top]

variable (x) in
/-- **Duality of the lattices over torsion classes**, for `S'` the annihilator of `S` for the
pairing `(y, w) ↦ ψ_f (ξ wᴴ y)`: the dual of `Λ_S` for the Riemann form of `B` is `Λ_{S'}`. Its
vectors are rational, as the dual of `Λ_S` lies in that of `Λ_0`. -/
theorem dualSubmodule_latticeOver
    (hS' : ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ S' ↔ ∀ z : n → 𝔸ᶠ[E],
      Submodule.Quotient.mk ∘ z ∈ S →
        finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y)) = 1) :
    x.form.riemannForm.dualSubmodule (x.latticeOver S) = x.latticeOver S' := by
  have h0 : x.form.riemannForm.dualSubmodule (x.latticeOver S) ≤
      x.form.riemannForm.dualSubmodule x.periodLattice :=
    fun _ hu l hl ↦ hu l (x.latticeOver_mono bot_le hl)
  have hle := h0.trans x.dualSubmodule_periodLattice_le_latticeOver_top
  rw [← inf_of_le_left hle, x.dualSubmodule_latticeOver_inf_latticeOver_top hS']

variable (x) in
/-- The lattice `Λ_Λ` over the Lagrangian `Λ` of `D` is its own dual for the Riemann form of `B`,
as `Λ` is its own annihilator. -/
theorem dualSubmodule_latticeOver_lagrangian :
    x.form.riemannForm.dualSubmodule (x.latticeOver D.lagrangian) = x.latticeOver D.lagrangian :=
  x.dualSubmodule_latticeOver D.mem_lagrangian_iff

variable (x) in
/-- `#S · Λ_S ⊆ Λ_0`: the index of `Λ_0` in `Λ_S` is the order of `S`. For `S = T` this is
`#T · Λ_T ⊆ Λ_0`. -/
theorem natCard_nsmul_mem_periodLattice {u : V} (hu : u ∈ x.latticeOver S) :
    Nat.card S • u ∈ x.periodLattice := by
  rw [← AddSubgroup.relIndex_bot_left, ← x.relIndex_latticeOver]
  exact AddSubgroup.nsmul_relIndex_mem _ hu

end PolarizedPeriodMap

end TauCeti
