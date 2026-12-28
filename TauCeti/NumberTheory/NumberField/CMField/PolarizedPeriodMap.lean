/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Restrict
public import TauCeti.NumberTheory.NumberField.CMField.PELData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.Analysis.Complex.AppellHumbert.SelfDual
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral
import TauCeti.NumberTheory.NumberField.CMField.Basic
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
`Σ_{φ ∈ Φ} 2 Re (φ(ξ) φ(z)ᴴ φ(β_Y) φ(y))` on `(E ⊗ ℝ)ⁿ`
(`TauCeti.PolarizedPeriodMap.riemannForm_periodMap_eq_finsum`, in
`TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.SignedFrame`, which needs the type
trace of `Φ`).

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

**The Appell–Humbert datum `(B, χ_D)`.** Multiplication by `c ∈ E`, carried to `V` through `Q`
(`TauCeti.PolarizedPeriodMap.scalarAction`), is adjoint to multiplication by `conj c` for `E_B`,
`E_B (c u, w) = E_B (u, conj c w)`, since the trace form on `Eⁿ` has this property. Let
`β₁ = #T β - ⌊#T / 2⌋ ∈ 𝓞_E` (`TauCeti.PELData.rescaledBeta`). Then `conj β₁ = 1 - β₁` gives
`E_B (β₁ u, w) + E_B (u, β₁ w) = E_B (u, w)`, multiplication by `β₁` maps `Λ_S` into itself for
`S ⊆ T` (as `#T · Λ_T ⊆ Λ_0`), and `E_B (β₁ l, m)` is an integer for `l, m ∈ Λ_Λ` (as `Λ_Λ` is its
own dual). So for every subgroup `L ⊆ Λ_Λ`, such as `Λ_0`, the form `B` with the canonical
multiplier `χ_D (l) = exp (πi E_B (β₁ l, l))` of `β₁` is a positive Appell–Humbert datum for `L`
(`TauCeti.PolarizedPeriodMap.appellHumbertData`). By Frobenius' dimension formula its theta
functions for the self-dual lattice `Λ_Λ` form a line.

## Main definitions

* `TauCeti.PolarizedPeriodMap D g ℓ V`: polarized period maps for `g` and `ℓ` onto `V`.
* `TauCeti.PolarizedPeriodMap.periodPoint`: the map `y ↦ Q y` from `Eⁿ` to `V`.
* `TauCeti.PolarizedPeriodMap.latticeOver`: the lattice `Λ_S` over a subgroup `S ⊆ T_n`.
* `TauCeti.PolarizedPeriodMap.periodLattice`: the period lattice `Λ_0`.
* `TauCeti.PolarizedPeriodMap.scalarAction`: multiplication by `c ∈ E` on `V`.
* `TauCeti.PolarizedPeriodMap.appellHumbertData`: the Appell–Humbert datum `(B, χ_D)` for a
  subgroup of `Λ_Λ`.

## Main results

* `TauCeti.PolarizedPeriodMap.relIndex_latticeOver`: `[Λ_{S'} : Λ_S] = [S' : S]`.
* `TauCeti.PolarizedPeriodMap.exists_finiteAdeleAddChar_eq_fourierChar_riemannForm`: there is a
  unit `ε` of `Ô_ℚ` with `ψ_f (ε ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = exp (2πi E_B (Q a, Q b))` for all
  `a, b ∈ Eⁿ`.
* `TauCeti.PolarizedPeriodMap.exists_riemannForm_eq_intCast_iff`: `E_B (Q a, Q b) ∈ ℤ` exactly when
  `ψ_f (ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = 1`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_latticeOver_inf_latticeOver_top`: the vectors of
  `Λ_{T_n}` in the dual of `Λ_S` form `Λ_{S'}`, for `S'` the annihilator of `S`;
  `TauCeti.PolarizedPeriodMap.dualSubmodule_latticeOver`: the dual of `Λ_S` is `Λ_{S'}`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_periodLattice`: the dual of `Λ_0` is `Λ_T`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_latticeOver_lagrangian`: `Λ_Λ` is its own dual.
* `TauCeti.PolarizedPeriodMap.finrank_eq`: `dim_ℂ V = n·f`, for `f` the number of embeddings in `Φ`.
* `TauCeti.PolarizedPeriodMap.discreteTopology_latticeOver`,
  `TauCeti.PolarizedPeriodMap.isZLattice_latticeOver`: for `S ⊆ T`, `Λ_S` is a full lattice.
* `TauCeti.PolarizedPeriodMap.natCard_nsmul_mem_periodLattice`: `#S · Λ_S ⊆ Λ_0`; in particular
  `#T · Λ_T ⊆ Λ_0`.
* `TauCeti.PolarizedPeriodMap.mem_latticeOver_comap_nsmulAddMonoidHom_iff`: for `m ≠ 0`, the
  lattice over `{y : m y ∈ S}` is `{u : m u ∈ Λ_S}`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_nsmul_periodLattice`: for `m ≠ 0`, the dual of `Λ_0`
  for `m E_B` is the lattice over `{y : m y ∈ T}`.
* `TauCeti.PolarizedPeriodMap.mem_latticeOver_ker_nsmulAddMonoidHom_iff`: for `m ≠ 0`, `u` lies
  over the `m`-torsion iff `m u ∈ Λ_0`; e.g. `u ∈ Λ_{T[r]} ↔ r u ∈ Λ_0`.
* `TauCeti.PolarizedPeriodMap.scalarAction_mem_latticeOver_rTorsion`: `c Λ_{T[r]} ⊆ Λ_{T[r]}`.
* `TauCeti.PolarizedPeriodMap.scalarAction_comm`: the actions of `c` and `c'` in `E` commute.
* `TauCeti.PolarizedPeriodMap.riemannForm_scalarAction_left`: `E_B (c u, w) = E_B (u, conj c w)`.
* `TauCeti.PolarizedPeriodMap.sum_riemannForm_scalarAction`: if `Σ_k conj (a_k) a_k = m`, then
  `Σ_k E_B (a_k u, a_k v) = m E_B (u, v)`.
* `TauCeti.PolarizedPeriodMap.riemannForm_scalarAction_rescaledBeta_add_eq_self`:
  `E_B (β₁ u, w) + E_B (u, β₁ w) = E_B (u, w)`.
* `TauCeti.PolarizedPeriodMap.scalarAction_rescaledBeta_mem_latticeOver`: for `S ⊆ T`,
  `β₁ Λ_S ⊆ Λ_S`.
* `TauCeti.PolarizedPeriodMap.exists_riemannForm_scalarAction_rescaledBeta_eq`: for `a, u ∈ Λ_T`,
  `E_B (a, β₁ u) ≡ -⌊#T / 2⌋ E_B (a, u)` modulo `ℤ`.
* `TauCeti.PolarizedPeriodMap.circleExp_riemannForm_scalarAction_rescaledBeta`: for `l ∈ Λ_0`,
  `exp (πi E_B (β₁ l, l)) = exp (πi E_B (β l, l))`.
* `TauCeti.PolarizedPeriodMap.semichar_appellHumbertData_apply`:
  `χ_D (l) = exp (πi E_B (β₁ l, l))`.
* `TauCeti.PolarizedPeriodMap.isAmpleType_appellHumbertData`: `(B, χ_D)` is of ample type.
* `TauCeti.PolarizedPeriodMap.finrank_thetaSpace_appellHumbertData_lagrangian`: the theta
  functions of `(B, χ_D)` for `Λ_Λ` form a line.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/ThetaModuli/PELThetaTori.lean`
  (`New.ThetaTori.PeriodMap`, `New.Variety.polarisationForm`,
  `New.Variety.fourierChar_polarisationForm`,
  `New.ThetaTori.PeriodMap.latticeOver`, `New.ThetaTori.PeriodMap.relIndex_latticeOver`,
  `New.ThetaTori.PeriodMap.dualLattice_inf_latticeOver_top`,
  `New.ThetaTori.PeriodMap.dualLattice_le_latticeOver_top`,
  `New.ThetaTori.PeriodMap.dualLattice_periodLattice`,
  `New.ThetaTori.PeriodMap.card_nsmul_mem_periodLattice`, `New.ThetaTori.PeriodMap.intAction`,
  `New.ThetaTori.PeriodMap.intAction_mem_periodLattice`,
  `New.ThetaTori.PeriodMap.intAction_rescaledBeta_mem_latticeOver`,
  `New.ThetaTori.PeriodMap.riemannForm_intAction_rescaledBeta`,
  `New.ThetaTori.PeriodMap.multiplier`, `New.ThetaTori.PeriodMap.isAppellHumbert_of_le`,
  `New.ThetaTori.PeriodMap.exists_generator_thetaSpace`); Apache 2.0, Copyright 2026 Anthropic,
  PBC. The definitions follow those declarations, with the rank given by a finite index type, the
  coordinates `Φ → n → ℂ` in place of the infinite places, and the polarization stated on `Eⁿ`.
* `TauCeti.PolarizedPeriodMap.exists_riemannForm_scalarAction_rescaledBeta_eq` is ported from
  `New.ThetaTori.PeriodMap.riemannPhase_rescaledBeta_eq` in
  `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean).
* For `TauCeti.PolarizedPeriodMap.circleExp_riemannForm_scalarAction_rescaledBeta`, compare the
  proof of `New.ThetaObject.TorusModel.fullStructure` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
* `TauCeti.PolarizedPeriodMap.mem_latticeOver_comap_nsmulAddMonoidHom_iff` (with its
  specializations `mem_latticeOver_ker_nsmulAddMonoidHom_iff` and `mem_latticeOver_rTorsion_iff`)
  is adapted from the proof of `New.ThetaTori.ThetaTorus.riemann_relation` in
  `src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0, Copyright 2026
  Anthropic, PBC).
* `TauCeti.PolarizedPeriodMap.dualSubmodule_nsmul_periodLattice` is adapted from the dual-lattice
  step of `New.ThetaTori.ThetaTorus.isCutOutAt_reduction` in
  `src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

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

/-- Two period points `Q y` and `Q z` differ by a vector of the period lattice `Λ_0` exactly when
`[y]_g = [z]_g`. -/
theorem periodPoint_sub_periodPoint_mem_periodLattice_iff {y z : n → E} :
    x.periodPoint y - x.periodPoint z ∈ x.periodLattice ↔ g.torsionClass y = g.torsionClass z := by
  rw [← map_sub, periodPoint_mem_latticeOver, AddSubgroup.mem_bot, map_sub, sub_eq_zero]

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
/-- **The Riemann form on period points, through `ψ_f`.** There is a unit `ε` of `Ô_ℚ` such that
`ψ_f (ε ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = exp (2πi E_B (Q a, Q b))` for all `a, b ∈ Eⁿ`. -/
theorem exists_finiteAdeleAddChar_eq_fourierChar_riemannForm :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ a b : n → E,
      finiteAdeleAddChar E (zhatUnitsMap E ε * (algebraMap E 𝔸ᶠ[E] D.xi *
        (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) ⬝ᵥ
          (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i)))) =
        Real.fourierChar (x.form.riemannForm (x.periodPoint a) (x.periodPoint b)) := by
  -- `ε` is the unit with `g* β_Y g = ε·1`
  obtain ⟨ε, hε⟩ := x.isFrameFor.exists_algebraMap_star_dotProduct_mulVec
  refine ⟨ε, fun a b ↦ ?_⟩
  calc _ = finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (D.xi * (star b ⬝ᵥ x.formMatrix *ᵥ a))) := by
        rw [mul_left_comm, ← hε, ← map_mul]
    _ = _ := by
        rw [finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply, periodPoint_apply,
          periodPoint_apply, x.riemannForm_periodMap_vecEmbedding]

variable (x) in
/-- **Integrality of the Riemann form on rational vectors.** For `a, b ∈ Eⁿ`, `E_B (Q a, Q b)` is
an integer exactly when `ψ_f (ξ (g⁻¹ b)ᴴ (g⁻¹ a)) = 1`. -/
theorem exists_riemannForm_eq_intCast_iff (a b : n → E) :
    (∃ k : ℤ, x.form.riemannForm (x.periodPoint a) (x.periodPoint b) = k) ↔
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi *
        (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) ⬝ᵥ
          (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i))) = 1 := by
  -- `exp (2πi E_B (Q a, Q b)) = ψ_f (ε ξ (g⁻¹ b)ᴴ (g⁻¹ a))`, and the unit `ε` does not change
  -- the kernel of `ψ_f`
  obtain ⟨ε, h⟩ := x.exists_finiteAdeleAddChar_eq_fourierChar_riemannForm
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
/-- The period points `Q y`, `y ∈ Eⁿ`, span `V` over `ℝ`, as they contain the period lattice. -/
theorem span_range_periodPoint : Submodule.span ℝ (Set.range x.periodPoint) = ⊤ :=
  eq_top_iff.mpr (x.span_periodLattice.ge.trans (Submodule.span_mono fun _ hu ↦
    let ⟨y, _, hy⟩ := mem_latticeOver.mp hu; ⟨y, hy⟩))

variable (x) in
include x in
/-- `V` is finite-dimensional over `ℂ`, as `Q` identifies it with `(E ⊗ ℝ)ⁿ` over `ℝ`. Together with
`TauCeti.PolarizedPeriodMap.discreteTopology_latticeOver` and
`TauCeti.PolarizedPeriodMap.isZLattice_latticeOver` this provides the instances under which the
theory of theta functions for the lattices `Λ_S` applies. -/
theorem finiteDimensional : FiniteDimensional ℂ V :=
  haveI := x.periodMap.finiteDimensional
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

variable (x) in
include x in
/-- The complex dimension of `V` is `n·f`, where `f` is the number of embeddings in the CM type,
as `Q` identifies `V` with `(ℂⁿ)^Φ` over `ℝ`. -/
theorem finrank_eq : Module.finrank ℂ V = Nat.card Φ * Fintype.card n := by
  rw [← x.periodMap.finrank_complex_eq, Module.finrank_fun_eq_nat_card_mul,
    Module.finrank_fintype_fun_eq_card]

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

variable (x) in
/-- For `m ≠ 0`, the lattice over the classes `y` with `m y ∈ S` is `{u : m u ∈ Λ_S}`. -/
theorem mem_latticeOver_comap_nsmulAddMonoidHom_iff {m : ℕ} (hm : m ≠ 0) {u : V} :
    u ∈ x.latticeOver (S.comap (nsmulAddMonoidHom m)) ↔ m • u ∈ x.latticeOver S := by
  have key (y : n → E) : m • x.periodPoint y ∈ x.latticeOver S ↔ m • g.torsionClass y ∈ S := by
    rw [← map_nsmul, periodPoint_mem_latticeOver, map_nsmul]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
    exact (key y).mpr hy
  obtain ⟨y, -, hyu⟩ := mem_latticeOver.mp hu
  have hmy : m • ((m : E)⁻¹ • y) = y := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]
  obtain rfl : u = x.periodPoint ((m : E)⁻¹ • y) := by
    refine smul_right_injective V (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0) ?_
    simp only [Nat.cast_smul_eq_nsmul, ← map_nsmul, hmy, hyu]
  exact periodPoint_mem_latticeOver.mpr ((key _).mp hu)

variable (x) in
/-- For `m ≠ 0`, the lattice over the `m`-torsion of `(E/𝓞)ⁿ` is `{u : m u ∈ Λ_0}`: the case
`S = 0` of `TauCeti.PolarizedPeriodMap.mem_latticeOver_comap_nsmulAddMonoidHom_iff`. -/
theorem mem_latticeOver_ker_nsmulAddMonoidHom_iff {m : ℕ} (hm : m ≠ 0) {u : V} :
    u ∈ x.latticeOver (nsmulAddMonoidHom (α := n → AdeleQuotient (𝓞 E) E) m).ker ↔
      m • u ∈ x.periodLattice := by
  rw [← AddMonoidHom.comap_bot]
  exact x.mem_latticeOver_comap_nsmulAddMonoidHom_iff hm

variable (x) in
/-- For `m ≠ 0`, the dual of `Λ_0` for `m E_B` is the lattice over the classes `y` with
`m y ∈ T`. -/
theorem dualSubmodule_nsmul_periodLattice {m : ℕ} (hm : m ≠ 0) :
    (m • x.form.riemannForm).dualSubmodule x.periodLattice =
      x.latticeOver (D.dualTorsion.comap (nsmulAddMonoidHom m)) := by
  ext u
  rw [x.mem_latticeOver_comap_nsmulAddMonoidHom_iff hm, ← x.dualSubmodule_periodLattice,
    LinearMap.BilinForm.mem_dualSubmodule, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [LinearMap.smul_apply, map_nsmul]

/-- `Λ_{T[r]}` is the set of `u` with `r u ∈ Λ_0`. -/
theorem mem_latticeOver_rTorsion_iff {u : V} :
    u ∈ x.latticeOver D.rTorsion ↔ D.paddedNorm • u ∈ x.periodLattice := by
  rw [D.rTorsion_eq_ker_nsmulAddMonoidHom,
    x.mem_latticeOver_ker_nsmulAddMonoidHom_iff D.paddedNorm_ne_zero]

variable (x) in
/-- `u ∈ Λ_Λ` whenever `r u ∈ Λ_0`, as `Λ` contains the classes killed by `r`. -/
theorem mem_latticeOver_lagrangian_of_nsmul_mem {u : V}
    (hu : D.paddedNorm • u ∈ x.periodLattice) : u ∈ x.latticeOver D.lagrangian :=
  x.latticeOver_mono D.rTorsion_le_lagrangian (mem_latticeOver_rTorsion_iff.mpr hu)

/-! ### Multiplication by elements of `E` -/

variable (x) in
/-- **Multiplication by `c ∈ E` on `V`**: the continuous complex linear map `Q ∘ c ∘ Q⁻¹`
(`TauCeti.CMType.IsPeriodMap.scalarAction`), where `c` acts on `(E ⊗ ℝ)ⁿ` as the scalar `c`. -/
def scalarAction : E →+* V →L[ℂ] V :=
  haveI := x.finiteDimensional
  (Module.End.toContinuousLinearMap V).toRingHom.comp x.isPeriodMap.scalarAction

variable (x) in
/-- Multiplication by `c ∈ E` on `V`, as a linear map, is that of the period map of `x`
(`TauCeti.CMType.IsPeriodMap.scalarAction`). -/
theorem coe_scalarAction (c : E) :
    (x.scalarAction c : V →ₗ[ℂ] V) = x.isPeriodMap.scalarAction c :=
  (rfl)

/-- The actions of two elements of `E` on `V` commute. -/
theorem scalarAction_comm (c c' : E) (v : V) :
    x.scalarAction c (x.scalarAction c' v) = x.scalarAction c' (x.scalarAction c v) := by
  simpa only [mul_apply_eq_comp] using
    DFunLike.congr_fun ((Commute.all c c').map x.scalarAction).eq v

variable (x) in
/-- Multiplication by `c ∈ E` on `V` corresponds under `Q` to the action of the scalar `c` on
`(E ⊗ ℝ)ⁿ`. -/
@[simp]
theorem scalarAction_periodMap (c : E) (y : Φ → n → ℂ) :
    x.scalarAction c (x.periodMap y) = x.periodMap (Φ.matrixAction (scalar n c) y) :=
  -- `x.scalarAction c` is `x.isPeriodMap.scalarAction c`, made continuous
  x.isPeriodMap.scalarAction_apply c y

variable (x) in
/-- On period points, multiplication by `c ∈ E` is `Q y ↦ Q (c y)`. -/
@[simp]
theorem scalarAction_periodPoint (c : E) (y : n → E) :
    x.scalarAction c (x.periodPoint y) = x.periodPoint (c • y) := by
  have h : scalar n c *ᵥ y = c • y := by
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [periodPoint_apply, periodPoint_apply, scalarAction_periodMap,
    CMType.matrixAction_vecEmbedding, h]

variable (x) in
/-- **Multiplication by `c ∈ E` is adjoint to multiplication by `conj c`** (`star c`) for the
Riemann form `E_B` of `B`: `E_B (c u, w) = E_B (u, conj c w)`. -/
theorem riemannForm_scalarAction_left (c : E) (u w : V) :
    x.form.riemannForm (x.scalarAction c u) w =
      x.form.riemannForm u (x.scalarAction (star c) w) := by
  -- both sides are real bilinear in `(u, w)`, so it suffices to compare them on period points
  have h : x.form.riemannForm.compl₁₂ ((x.scalarAction c : V →ₗ[ℂ] V).restrictScalars ℝ)
      LinearMap.id = x.form.riemannForm.compl₂
        ((x.scalarAction (star c) : V →ₗ[ℂ] V).restrictScalars ℝ) := by
    refine LinearMap.ext_on_range x.span_range_periodPoint fun y ↦
      LinearMap.ext_on_range x.span_range_periodPoint fun z ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.id_apply,
      LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe, scalarAction_periodPoint]
    simp only [periodPoint_apply, x.riemannForm_periodMap_vecEmbedding, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, star_smul, star_star, smul_dotProduct]
  simpa using LinearMap.congr_fun₂ h u w

/-- If `Σ_k conj (a_k) a_k = m`, then `Σ_k E_B (a_k u, a_k v) = m E_B (u, v)`. -/
theorem sum_riemannForm_scalarAction {K : Type*} [Fintype K] {a : K → E} {m : ℕ}
    (ha : ∑ k, star (a k) * a k = m) (u v : V) :
    ∑ k, x.form.riemannForm (x.scalarAction (a k) u) (x.scalarAction (a k) v) =
      m * x.form.riemannForm u v := by
  simp only [riemannForm_scalarAction_left,
    ← mul_apply_eq_comp (x.scalarAction _) (x.scalarAction _), ← map_mul]
  rw [← map_sum (x.form.riemannForm u), ← sum_apply, ← map_sum x.scalarAction, ha, map_natCast,
    ContinuousLinearMap.natCast_apply, map_nsmul, nsmul_eq_mul]

variable (x) in
/-- `β₁ = #T β - ⌊#T / 2⌋` (`TauCeti.PELData.rescaledBeta`) is an **adjoint half** for the
Riemann form `E_B` of `B`: `E_B (β₁ u, w) + E_B (u, β₁ w) = E_B (u, w)`, as
`conj β₁ = 1 - β₁`. -/
theorem riemannForm_scalarAction_rescaledBeta_add_eq_self (u w : V) :
    x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) w +
        x.form.riemannForm u (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) w) =
      x.form.riemannForm u w := by
  have h : star (algebraMap (𝓞 E) E D.rescaledBeta) = 1 - algebraMap (𝓞 E) E D.rescaledBeta := by
    rw [IsCMField.star_eq_complexConj, ← map_one (algebraMap (𝓞 E) E), ← map_sub,
      ← D.conj_rescaledBeta]
    exact (IsCMField.coe_ringOfIntegersComplexConj (K := E) _).symm
  rw [riemannForm_scalarAction_left, h]
  simp only [map_sub, map_one, _root_.sub_apply, one_apply_eq_self, sub_add_cancel]

variable (x) in
/-- Multiplication by an integer `c ∈ 𝓞_E` maps `Λ_S` into itself when `c S ⊆ S`; for instance it
maps the period lattice `Λ_0` into itself. -/
theorem scalarAction_mem_latticeOver (c : 𝓞 E) (hS : ∀ s ∈ S, c • s ∈ S) {u : V}
    (hu : u ∈ x.latticeOver S) : x.scalarAction (algebraMap (𝓞 E) E c) u ∈ x.latticeOver S := by
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
  rw [scalarAction_periodPoint, algebraMap_smul, periodPoint_mem_latticeOver, map_smul]
  exact hS _ hy

variable (x) in
/-- Multiplication by an integer `c ∈ 𝓞_E` maps the period lattice `Λ_0` into itself. -/
theorem scalarAction_mem_periodLattice (c : 𝓞 E) {u : V} (hu : u ∈ x.periodLattice) :
    x.scalarAction (algebraMap (𝓞 E) E c) u ∈ x.periodLattice :=
  x.scalarAction_mem_latticeOver c (fun s hs ↦ by simp [AddSubgroup.mem_bot.mp hs]) hu

/-- Multiplication by `c ∈ 𝓞_E` maps `Λ_{T[r]}` into itself, as `T[r]` is an `𝓞_E`-submodule. -/
theorem scalarAction_mem_latticeOver_rTorsion (c : 𝓞 E) {u : V}
    (hu : u ∈ x.latticeOver D.rTorsion) :
    x.scalarAction (algebraMap (𝓞 E) E c) u ∈ x.latticeOver D.rTorsion := by
  rw [mem_latticeOver_rTorsion_iff, ← map_nsmul]
  exact x.scalarAction_mem_periodLattice c (mem_latticeOver_rTorsion_iff.mp hu)

variable (x) in
/-- Multiplication by `β₁ = #T β - ⌊#T / 2⌋` is `u ↦ β (#T u) - ⌊#T / 2⌋ u`. -/
theorem scalarAction_rescaledBeta_eq_sub (u : V) :
    x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u =
      x.scalarAction (algebraMap (𝓞 E) E D.beta) (Nat.card D.dualTorsion • u) -
        (Nat.card D.dualTorsion / 2) • u := by
  simp [D.rescaledBeta_def, map_nsmul]

variable (x) in
/-- For `S ⊆ T`, multiplication by `β₁ = #T β - ⌊#T / 2⌋` maps `Λ_S` into itself. -/
theorem scalarAction_rescaledBeta_mem_latticeOver (hS : S ≤ D.dualTorsion) {u : V}
    (hu : u ∈ x.latticeOver S) :
    x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u ∈ x.latticeOver S := by
  rw [scalarAction_rescaledBeta_eq_sub]
  exact sub_mem (x.latticeOver_mono bot_le (x.scalarAction_mem_periodLattice D.beta
    (x.natCard_nsmul_mem_periodLattice (x.latticeOver_mono hS hu)))) (nsmul_mem hu _)

variable (x) in
/-- `E_B (β₁ l, m)` is an integer for `l, m ∈ Λ_Λ`. -/
theorem exists_riemannForm_scalarAction_rescaledBeta_eq_intCast {l m : V}
    (hl : l ∈ x.latticeOver D.lagrangian) (hm : m ∈ x.latticeOver D.lagrangian) :
    ∃ k : ℤ, x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l) m = k :=
  LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule
    (x.dualSubmodule_latticeOver_lagrangian.ge
      (x.scalarAction_rescaledBeta_mem_latticeOver D.lagrangian_le_dualTorsion hl)) hm

/-- **The congruence of `E_B (a, β₁ u)`**: for `a, u ∈ Λ_T`, `E_B (a, β₁ u)` is congruent to
`-⌊#T / 2⌋ E_B (a, u)` modulo `ℤ`, as `β₁ u = β (#T u) - ⌊#T / 2⌋ u` with `β (#T u) ∈ Λ_0`. -/
theorem exists_riemannForm_scalarAction_rescaledBeta_eq {a u : V}
    (ha : a ∈ x.latticeOver D.dualTorsion) (hu : u ∈ x.latticeOver D.dualTorsion) :
    ∃ k : ℤ, x.form.riemannForm a (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) =
      k - (Nat.card D.dualTorsion / 2 : ℕ) * x.form.riemannForm a u := by
  obtain ⟨k, hk⟩ := LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule
    (x.latticeOver_le_dualSubmodule_periodLattice le_rfl ha)
    (x.scalarAction_mem_periodLattice D.beta (x.natCard_nsmul_mem_periodLattice hu))
  refine ⟨k, ?_⟩
  rw [scalarAction_rescaledBeta_eq_sub, map_sub, hk, map_nsmul, nsmul_eq_mul]

variable (x) in
/-- For `l ∈ Λ_0`, `exp (πi E_B (β₁ l, l)) = exp (πi E_B (β l, l))`. -/
theorem circleExp_riemannForm_scalarAction_rescaledBeta
    {l : V} (hl : l ∈ x.periodLattice) :
    Circle.exp (Real.pi * x.form.riemannForm
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l) l) =
      Circle.exp (Real.pi * x.form.riemannForm
        (x.scalarAction (algebraMap (𝓞 E) E D.beta) l) l) := by
  -- the two arguments differ by `(#T - 1) E_B (β l, l)`, an even integer
  obtain ⟨k, hk⟩ := LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule
    (x.latticeOver_le_dualSubmodule_periodLattice bot_le
      (x.scalarAction_mem_periodLattice D.beta hl)) hl
  obtain ⟨t, ht⟩ := D.odd_natCard_dualTorsion
  rw [x.scalarAction_rescaledBeta_eq_sub, map_sub, LinearMap.sub_apply]
  simp only [map_nsmul, LinearMap.smul_apply, ContinuousLinearMap.riemannForm_self, nsmul_eq_mul,
    mul_zero, sub_zero]
  rw [hk, ht]
  have h : Real.pi * (((2 * t + 1 : ℕ) : ℝ) * k) = 2 * Real.pi * ((t * k : ℤ) : ℝ) +
      Real.pi * k := by
    push_cast
    ring
  rw [h, Circle.exp_add, Circle.exp_two_pi_mul_int, one_mul]

/-! ### The Appell–Humbert datum `(B, χ_D)` -/

variable (x) in
/-- **The Appell–Humbert datum `(B, χ_D)`** of a polarized period map, for a subgroup `L ⊆ Λ_Λ`
such as the period lattice `Λ_0`: the form `B` with the canonical multiplier
(`TauCeti.AppellHumbertData.ofCanonicalSemichar`) of multiplication by `β₁ = #T β - ⌊#T / 2⌋`,
`χ_D (l) = exp (πi E_B (β₁ l, l))` (`TauCeti.PolarizedPeriodMap.semichar_appellHumbertData_apply`).
It is a datum because `β₁` is an adjoint half for `E_B` and `E_B (β₁ l, m)` is an integer for
`l, m ∈ Λ_Λ`. -/
def appellHumbertData (L : Submodule ℤ V) (hL : L ≤ x.latticeOver D.lagrangian) :
    AppellHumbertData L :=
  AppellHumbertData.ofCanonicalSemichar x.form x.re_form_comm
    (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta))
    (fun u w ↦ by
      simpa only [ContinuousLinearMap.riemannForm_apply] using
        x.riemannForm_scalarAction_rescaledBeta_add_eq_self u w)
    fun l m ↦ by
      simpa only [ContinuousLinearMap.riemannForm_apply] using
        x.exists_riemannForm_scalarAction_rescaledBeta_eq_intCast (hL l.property) (hL m.property)

variable {L K : Submodule ℤ V} (hL : L ≤ x.latticeOver D.lagrangian)

/-- The form of `(B, χ_D)` is `B`. -/
@[simp]
theorem form_appellHumbertData : (x.appellHumbertData L hL).form = x.form :=
  AppellHumbertData.form_ofCanonicalSemichar ..

/-- The Riemann form of `(B, χ_D)` is the Riemann form `E_B` of `B`. -/
@[simp]
theorem riemannForm_appellHumbertData :
    (x.appellHumbertData L hL).riemannForm = x.form.riemannForm := by
  rw [AppellHumbertData.riemannForm_eq_form_riemannForm, form_appellHumbertData]

/-- `β₁` is an adjoint half for the Riemann form of `(B, χ_D)`:
`E_B (β₁ u, w) + E_B (u, β₁ w) = E_B (u, w)`, the hypothesis of the Heisenberg law for the
normalised translations of `(B, χ_D)` and `β₁`. -/
theorem riemannForm_appellHumbertData_scalarAction_rescaledBeta_add_eq_self (u w : V) :
    (x.appellHumbertData L hL).riemannForm
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) w +
        (x.appellHumbertData L hL).riemannForm u
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) w) =
      (x.appellHumbertData L hL).riemannForm u w := by
  rw [riemannForm_appellHumbertData]
  exact x.riemannForm_scalarAction_rescaledBeta_add_eq_self u w

/-- The semicharacter of `(B, χ_D)` is `χ_D (l) = exp (πi E_B (β₁ l, l))`. By definition it is the
canonical multiplier `exp (πi E_B (l, β₁ l))`; the two agree, as `E_B (β₁ l, l)` is an integer. -/
@[simp]
theorem semichar_appellHumbertData_apply (l : L) :
    (x.appellHumbertData L hL).semichar l = Circle.exp
      (π * x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l) l) := by
  obtain ⟨k, hk⟩ :=
    x.exists_riemannForm_scalarAction_rescaledBeta_eq_intCast (hL l.property) (hL l.property)
  -- by definition the semicharacter is the canonical multiplier `exp (πi E_B (l, β₁ l))`
  have h : (x.appellHumbertData L hL).semichar l = Circle.exp
      (π * x.form.riemannForm l (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l)) := by
    rw [← riemannForm_appellHumbertData hL]
    exact AppellHumbertData.semichar_ofCanonicalSemichar_eq_circleExp ..
  -- which is `exp (-πi k)` for `k = E_B (β₁ l, l)`, and `exp (πi k)² = exp (2πi k) = 1`
  rw [h, ContinuousLinearMap.riemannForm_swap, hk, mul_neg, Circle.exp_neg]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← Circle.exp_add, ← two_mul, ← mul_assoc, Circle.exp_two_pi_mul_int]

/-- `χ_D (l)² = 1` on `L`. -/
theorem semichar_appellHumbertData_apply_sq_eq_one (l : L) :
    (x.appellHumbertData L hL).semichar l ^ 2 = 1 :=
  AppellHumbertData.semichar_ofCanonicalSemichar_apply_sq_eq_one ..

/-- The theta functions of `(B, χ_D)` are the entire functions fixed by the normalised
translations `N_l` by `l ∈ L` for `β₁`. -/
theorem mem_thetaSpace_appellHumbertData_iff {f : V → ℂ} :
    f ∈ (x.appellHumbertData L hL).thetaSpace ↔ Differentiable ℂ f ∧ ∀ l : L,
      (x.appellHumbertData L hL).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) l f = f :=
  AppellHumbertData.mem_thetaSpace_ofCanonicalSemichar_iff ..

/-- `(B, χ_D)` is positive, as the Riemann form of `B` is. -/
theorem isPositive_appellHumbertData : (x.appellHumbertData L hL).IsPositive := by
  rw [AppellHumbertData.isPositive_iff_hasPositiveRiemannForm, form_appellHumbertData]
  exact x.hasPositiveRiemannForm

/-- `(B, χ_D)` is of ample type: it is positive and `χ_D² = 1`. -/
theorem isAmpleType_appellHumbertData : (x.appellHumbertData L hL).IsAmpleType :=
  ⟨x.isPositive_appellHumbertData hL, isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, two_pos, funext (x.semichar_appellHumbertData_apply_sq_eq_one hL)⟩⟩

/-- The restriction of `(B, χ_D)` for `L` to a subgroup `K ⊆ L` is `(B, χ_D)` for `K`. -/
@[simp]
theorem restrict_appellHumbertData (h : K ≤ L) :
    (x.appellHumbertData L hL).restrict h = x.appellHumbertData K (h.trans hL) :=
  AppellHumbertData.restrict_ofCanonicalSemichar ..

/-- A theta function of `(B, χ_D)` for `L` is a theta function of `(B, χ_D)` for every subgroup
`K ⊆ L`. -/
theorem thetaSpace_appellHumbertData_le (h : K ≤ L) :
    (x.appellHumbertData L hL).thetaSpace ≤ (x.appellHumbertData K (h.trans hL)).thetaSpace := by
  rw [← x.restrict_appellHumbertData hL h]
  exact AppellHumbertData.thetaSpace_le_thetaSpace_restrict _ _

/-- The normalised translations of `(B, χ_D)` do not depend on the subgroup `L`. -/
theorem normalizedTranslate_appellHumbertData_of_le (h : K ≤ L) (b : V →L[ℂ] V) (a : V) :
    (x.appellHumbertData K (h.trans hL)).normalizedTranslate b a =
      (x.appellHumbertData L hL).normalizedTranslate b a := by
  rw [← x.restrict_appellHumbertData hL h, AppellHumbertData.normalizedTranslate_restrict]

variable (x) in
/-- **The theta functions of `(B, χ_D)` for `Λ_Λ` form a line**, as `Λ_Λ` is a full lattice that is
its own dual for `E_B` (Frobenius' dimension formula). -/
theorem finrank_thetaSpace_appellHumbertData_lagrangian :
    Module.finrank ℂ (x.appellHumbertData _ le_rfl).thetaSpace = 1 := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  have := x.isZLattice_latticeOver D.lagrangian_le_dualTorsion
  rw [(x.isPositive_appellHumbertData le_rfl).finrank_thetaSpace_eq_one_iff,
    riemannForm_appellHumbertData, x.dualSubmodule_latticeOver_lagrangian]

end PolarizedPeriodMap

end TauCeti
