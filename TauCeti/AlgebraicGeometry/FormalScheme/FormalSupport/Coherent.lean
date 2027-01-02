/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport

import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf.Pullback
import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-!
# Coherent modules with formal support

Let `X` be a formal scheme and `Y = V(𝒥)` the closed formal subscheme cut out by an ideal sheaf
`𝒥`. The coherent `𝒪_X`-modules formally supported on `Y`, that is, locally killed by a power of
`𝒥`, form a full subcategory `Coh_Y(X)` of the `𝒪_X`-modules
(`TauCeti.FormalScheme.IdealSheafData.cohSupported`). It contains zero and is closed under
cokernels, extensions and finite direct sums. If `𝒪_X` is a coherent sheaf of rings, for instance if
`X` is locally noetherian, it is also closed under kernels, so that `Coh_Y(X)` is an abelian
category whose inclusion in the `𝒪_X`-modules is exact. As a subcategory of `Coh(X)` it is then a
Serre subcategory, since formal support is a Serre class.

`Coh_Y(X)` grows with `Y`, and with full support it consists of all coherent modules. It is the
category whose Grothendieck group receives the homology classes of strict complexes with support
in `Y`.

## Main definitions

* `cohSupported 𝒥`: the coherent `𝒪_X`-modules formally supported on `V(𝒥)`.

## Main results

* `cohSupported_anti`, `cohSupported_bot`: the dependence on `Y`.
* `cohSupported_cokernel_ι`: the structure sheaf of `V(𝒥)` lies in `Coh_Y(X)` if `𝒥` is of finite
  type.
* `cohSupported_kernel_pullback_map_ι`: if `𝒥` is of finite presentation and `𝒪_Z` is a coherent
  sheaf of rings, the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X` lies in `Coh_Y(Z)` for every `Y` containing
  `f⁻¹ V(𝒥)`.
* The instances for zero, finite products, cokernels, extensions and, if `𝒪_X` is a coherent sheaf
  of rings, kernels, which make the full subcategory of `cohSupported 𝒥` abelian.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 𝒦 : X.IdealSheafData}

/-- The coherent `𝒪_X`-modules formally supported on the closed formal subscheme `Y = V(𝒥)`, often
written `Coh_Y(X)`: the locally finitely presented modules which are, locally on `X`, killed by a
power of `𝒥`. -/
def cohSupported (𝒥 : X.IdealSheafData) : ObjectProperty X.Modules :=
  SheafOfModules.isFinitePresentation X.ringCatSheaf ⊓ 𝒥.formallySupported

/-- A module lies in `Coh_Y(X)` exactly when it is coherent and formally supported on `Y`. -/
theorem cohSupported_iff {F : X.Modules} :
    𝒥.cohSupported F ↔ F.IsFinitePresentation ∧ 𝒥.formallySupported F :=
  Iff.rfl

/-- The modules in `Coh_Y(X)` are coherent. -/
theorem cohSupported_le_isFinitePresentation :
    𝒥.cohSupported ≤ SheafOfModules.isFinitePresentation X.ringCatSheaf :=
  inf_le_left

/-- The class `Coh_Y(X)` grows with `Y`: if `𝒦 ≤ 𝒥`, a coherent module formally supported on
`V(𝒥)` is formally supported on the larger `V(𝒦)`. -/
@[gcongr]
theorem cohSupported_anti (h : 𝒦 ≤ 𝒥) : 𝒥.cohSupported ≤ 𝒦.cohSupported :=
  inf_le_inf_left _ (formallySupported_anti h)

/-- With full support, `Coh_X(X)` consists of all coherent modules. -/
@[simp]
theorem cohSupported_bot :
    (⊥ : X.IdealSheafData).cohSupported = SheafOfModules.isFinitePresentation X.ringCatSheaf := by
  rw [cohSupported, formallySupported_bot, inf_top_eq]

/-- The structure sheaf lies in `Coh_X(X)`. -/
theorem cohSupported_unit :
    (⊥ : X.IdealSheafData).cohSupported (SheafOfModules.unit X.ringCatSheaf) :=
  cohSupported_iff.mpr ⟨inferInstance, by simp⟩

/-- If `𝒥` is of finite type, the structure sheaf `𝒪_X ⧸ 𝒥` of `V(𝒥)`, as an `𝒪_X`-module, lies in
`Coh_Y(X)`. -/
theorem cohSupported_cokernel_ι [𝒥.toSheafOfModules.IsFiniteType] :
    𝒥.cohSupported (cokernel 𝒥.ι) := by
  have h := formallySupported_cokernel_pow_ι 𝒥 1
  rw [pow_one] at h
  exact cohSupported_iff.mpr ⟨inferInstance, h⟩

/-- The tensor product of a module in `Coh_Y(X)` and one in `Coh_Z(X)` lies in `Coh_{Y ∩ Z}(X)`,
where `Y ∩ Z = V(𝒥 ⊔ 𝒦)`. -/
theorem cohSupported_sup_tensorObj {F G : X.Modules} (hF : 𝒥.cohSupported F)
    (hG : 𝒦.cohSupported G) : (𝒥 ⊔ 𝒦).cohSupported (F ⊗ G) :=
  cohSupported_iff.mpr ⟨(SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_tensor hF.1 hG.1,
    formallySupported_sup_tensorObj hF.2 hG.2⟩

instance : 𝒥.cohSupported.ContainsZero := by
  rw [cohSupported]; infer_instance

instance : 𝒥.cohSupported.IsClosedUnderFiniteProducts := by
  rw [cohSupported]; infer_instance

/-- `Coh_Y(X)` is closed under cokernels: coherent modules are, and formal support passes to
quotients. -/
instance : 𝒥.cohSupported.IsClosedUnderCokernels where
  cokernels_le _ := fun ⟨_, _, hk, hf⟩ ↦
    ⟨ObjectProperty.prop_of_isColimit_cokernelCofork _ hk hf.1.1 hf.2.1,
      ObjectProperty.prop_of_isColimit_cokernelCofork _ hk hf.1.2 hf.2.2⟩

/-- If `𝒪_X` is a coherent sheaf of rings, for instance if `X` is locally noetherian, `Coh_Y(X)` is
closed under kernels, so that it is an abelian full subcategory of the `𝒪_X`-modules: coherent
modules are then closed under kernels, and formal support passes to submodules. -/
instance [X.sheaf.IsCoherentRing] : 𝒥.cohSupported.IsClosedUnderKernels where
  kernels_le _ := fun ⟨_, _, hk, hf⟩ ↦
    ⟨ObjectProperty.prop_of_isLimit_kernelFork _ hk hf.1.1 hf.2.1,
      ObjectProperty.prop_of_isLimit_kernelFork _ hk hf.1.2 hf.2.2⟩

/-- Let `𝒥` be of finite presentation and `f : Z ⟶ X` a morphism from a formal scheme whose
structure sheaf is coherent. Then the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`, which is the sheaf
`Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)`, lies in `Coh_Y(Z)` for every closed formal subscheme `Y = V(ℒ)` of `Z`
containing `f⁻¹ V(𝒥)`. -/
theorem cohSupported_kernel_pullback_map_ι {Z : FormalScheme.{u}} {ℒ : Z.IdealSheafData}
    {f : Z ⟶ X} [𝒥.toSheafOfModules.IsFinitePresentation] [Z.sheaf.IsCoherentRing]
    (h : ℒ ≤ 𝒥.extension f) : ℒ.cohSupported (kernel ((Modules.pullback f).map 𝒥.ι)) :=
  cohSupported_iff.mpr
    ⟨(SheafOfModules.isFinitePresentation Z.ringCatSheaf).prop_kernel _
      (Modules.isFinitePresentation_pullback f _) (Modules.isFinitePresentation_pullback f _),
    formallySupported_of_pow_le_annihilator (n := 1) <|
      (pow_one ℒ).trans_le (h.trans (extension_le_annihilator_kernel_pullback_map_ι 𝒥 f))⟩

/-- `Coh_Y(X)` is closed under extensions: coherent modules are, and formal support is a Serre
class. -/
instance : 𝒥.cohSupported.IsClosedUnderExtensions := by
  rw [cohSupported]; infer_instance

/-- The coherent modules formally supported on `V(𝒥)` form an essentially `u + 1`-small category.
When `𝒪_X` is a coherent sheaf of rings, for instance when `X` is locally noetherian, this category
is abelian, and its abelian `K₀` is then defined in `Type (u + 1)`. -/
instance essentiallySmall_cohSupported (𝒥 : X.IdealSheafData) :
    EssentiallySmall.{u + 1} 𝒥.cohSupported.FullSubcategory :=
  essentiallySmallSelf.{u + 1, u, u + 1} _

end TauCeti.FormalScheme.IdealSheafData
