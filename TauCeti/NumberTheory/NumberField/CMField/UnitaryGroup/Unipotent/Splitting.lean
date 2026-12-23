/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Radical

/-!
# The unipotent radical of an isotropic splitting

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames of signs `s` and `s₀`, and
`D` a rational isotropic splitting of `V` over `V₀` along `p`. The frame `k` of `D` over the adeles
spans an isotropic subspace, and the adelic unipotent radical attached to it
(`TauCeti.adelicUnipotentRadical`) consists of the adelic unipotent elements `n(c, b)` of `D`
(`TauCeti.IsotropicSplitting.adelicUnipotent`).

## Main definitions

* `TauCeti.IsotropicSplitting.adelicK`: the frame `k` over the adeles, as one matrix. It is
  `x⁻¹ k`, the matrix `V.adelicFrameInvMul D.k` (`TauCeti.IsotropicSplitting.adelicK_eq`).

## Main results

* `TauCeti.IsotropicSplitting.mem_adelicUnipotentRadical_adelicK_iff`: the unipotent radical
  attached to `k` consists of the `n(c, b)`.

## Attribution

Adapted from `New.Exchange.radicalSubgroup` and `New.Exchange.mem_radicalSubgroup_iff` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the splitting is along one line and the radical is
defined as the set of the `n(c, b)`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

/-- The frame `k` of a rational splitting over the adeles, as one matrix: it is `x⁻¹ k`, and its
components are the frames `k` of the archimedean and of the finite adelic splittings. -/
def adelicK : Matrix n p 𝔸[E] :=
  V.adelicFrameInvMul D.k

/-- The adelic frame `k` is the adelic matrix `x⁻¹ k` of the rational frame `k`. -/
theorem adelicK_eq : D.adelicK = V.adelicFrameInvMul D.k := by
  rw [adelicK]

/-- The infinite component of the adelic frame `k`. -/
@[simp]
theorem map_fst_adelicK : D.adelicK.map Prod.fst = D.infiniteSplitting.k := by
  rw [adelicK, V.map_fst_adelicFrameInvMul, infiniteSplitting_k, coe_units_inv]

/-- The finite component of the adelic frame `k`. -/
@[simp]
theorem map_snd_adelicK : D.adelicK.map Prod.snd = D.finiteSplitting.k := by
  rw [adelicK, V.map_snd_adelicFrameInvMul, finiteSplitting_k, coe_units_inv]

/-- The adelic unipotent radical attached to the adelic frame `k` of a rational splitting consists
of the adelic unipotent elements `n(c, b)` of the splitting. -/
theorem mem_adelicUnipotentRadical_adelicK_iff {g : adelicUnitaryGroup E s} :
    g ∈ adelicUnipotentRadical s D.adelicK ↔ ∃ c b, D.adelicUnipotent hj c b = g := by
  rw [mem_adelicUnipotentRadical_iff, map_fst_adelicK, map_snd_adelicK,
    D.infiniteSplitting.mem_unipotentRadical_iff_exists_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj),
    D.finiteSplitting.mem_unipotentRadical_iff_exists_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
  constructor
  · rintro ⟨⟨c₁, b₁, h₁⟩, c₂, b₂, h₂⟩
    exact ⟨(c₁, c₂), (b₁, b₂), Subtype.ext (Prod.ext ((D.adelicUnipotent_fst hj _ _).trans h₁)
      ((D.adelicUnipotent_snd hj _ _).trans h₂))⟩
  · rintro ⟨c, b, rfl⟩
    exact ⟨⟨c.1, b.1, (D.adelicUnipotent_fst hj c b).symm⟩,
      c.2, b.2, (D.adelicUnipotent_snd hj c b).symm⟩

/-- Every adelic unipotent element `n(c, b)` lies in the adelic unipotent radical attached to the
adelic frame `k`. -/
@[simp]
theorem adelicUnipotent_mem_adelicUnipotentRadical
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c b ∈ adelicUnipotentRadical s D.adelicK :=
  (D.mem_adelicUnipotentRadical_adelicK_iff hj).2 ⟨c, b, rfl⟩

end TauCeti.IsotropicSplitting
