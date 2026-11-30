/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Prod

/-!
# The determinant of an orthogonal sum: checks

`det (Ō_K ⊕ Ō_K) ≅ Ō_K` isometrically, through `⋀¹ Ō_K ⊗ ⋀¹ Ō_K ≅ ⋀² (Ō_K ⊕ Ō_K)`, and this
isometry sends `1` to `e₁ ∧ e₂`. The determinant of an orthogonal sum has rank one.
-/

public section

open scoped TensorProduct

open NumberField TauCeti

namespace TauCeti.HermitianDetProdChecks

variable {K : Type*} [Field K] [NumberField K]

/-- The isometry `Ō_K ≅ Ō_K ⊗ Ō_K ≅ ⋀¹ Ō_K ⊗ ⋀¹ Ō_K ≅ ⋀² (Ō_K ⊕ Ō_K)`. -/
noncomputable def trivialIsometryEquivDetProd :
    HermitianMetric.IsometryEquiv (HermitianMetric.trivial K)
      (((HermitianMetric.trivial K).prod (HermitianMetric.trivial K)).exteriorPower 2) :=
  ((HermitianMetric.tensorLId (HermitianMetric.trivial K)).symm.trans
    ((HermitianMetric.trivial K).isometryEquivExteriorPowerOne.symm.tmul
      (HermitianMetric.trivial K).isometryEquivExteriorPowerOne.symm)).trans
    ((HermitianMetric.trivial K).isometryEquivWedgeTensor (HermitianMetric.trivial K)
      (Module.finrank_self _) (Module.finrank_self _) rfl)

/-- `det (Ō_K ⊕ Ō_K) ≅ Ō_K` sends `1` to `e₁ ∧ e₂`. -/
example : trivialIsometryEquivDetProd (K := K) 1 =
    exteriorPower.ιMulti (𝓞 K) 2 ![(1, 0), (0, 1)] := by
  set e := (HermitianMetric.trivial K).isometryEquivExteriorPowerOne
  have he : e (exteriorPower.ιMulti (𝓞 K) 1 ![1]) = 1 := by
    rw [HermitianMetric.isometryEquivExteriorPowerOne_apply, exteriorPower.oneEquiv_ιMulti]
    rfl
  have h1 : e.symm 1 = exteriorPower.ιMulti (𝓞 K) 1 ![1] := by
    calc e.symm 1 = e.symm (e (exteriorPower.ιMulti (𝓞 K) 1 ![1])) := by rw [he]
      _ = exteriorPower.ιMulti (𝓞 K) 1 ![1] := HermitianMetric.IsometryEquiv.symm_apply_apply _ _
  have hl : (HermitianMetric.tensorLId (HermitianMetric.trivial K)).symm 1 =
      (1 : 𝓞 K) ⊗ₜ[𝓞 K] (1 : 𝓞 K) := by
    conv_lhs => rw [← one_smul (𝓞 K) (1 : 𝓞 K),
      ← HermitianMetric.tensorLId_apply_tmul (HermitianMetric.trivial K)]
    exact HermitianMetric.IsometryEquiv.symm_apply_apply _ _
  rw [trivialIsometryEquivDetProd, HermitianMetric.IsometryEquiv.trans_apply,
    HermitianMetric.IsometryEquiv.trans_apply, hl, HermitianMetric.IsometryEquiv.tmul_apply_tmul,
    h1, HermitianMetric.isometryEquivWedgeTensor_apply, exteriorPower.wedgeTensor_tmul_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The determinant of an orthogonal sum of hermitian vector bundles is a line, and is isometric
to the tensor product of the determinants. -/
example (E F : HermitianBundle K) :
    (E.prod F).det.rank = 1 ∧
      Nonempty (HermitianMetric.IsometryEquiv (E.det.tmul F.det).metric (E.prod F).det.metric) :=
  ⟨HermitianBundle.rank_det _, ⟨E.isometryEquivDetProd F⟩⟩

end TauCeti.HermitianDetProdChecks
