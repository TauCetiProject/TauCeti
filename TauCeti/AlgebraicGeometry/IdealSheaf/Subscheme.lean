/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Sections vanishing on the closed subscheme of an ideal sheaf

Let `I` be an ideal sheaf on a scheme `X`, with closed subscheme `ι : V(I) ⟶ X`. Over an affine
open `U`, Mathlib identifies the kernel of `ι^♯ : Γ(X, U) → Γ(V(I), ι⁻¹ U)` with `I(U)`
(`AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι_app`). Over an arbitrary open `U`, the
sections of `I` are not recorded directly, and this file describes the kernel through affine
opens: a section over `U` vanishes on `V(I)` exactly when its restriction to every affine open
`V ⊆ U` lies in `I(V)`. This lets conditions on the sections of an ideal sheaf, such as being nil
of bounded exponent, be stated on affine opens and used on every open.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.mem_ker_subschemeι_app_iff`: over every open `U`, a
  section lies in the kernel of `Γ(X, U) → Γ(V(I), ι⁻¹ U)` exactly when its restriction to every
  affine open `V ⊆ U` lies in `I(V)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι_app_mono`: these kernels grow with `I`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Over every open `U`, a section `a` vanishes on the closed subscheme `V(I)` exactly when its
restriction to every affine open `V ⊆ U` lies in `I(V)`. Over an affine open this is
`ker_subschemeι_app`. -/
theorem mem_ker_subschemeι_app_iff (I : X.IdealSheafData) (U : X.Opens) (a : Γ(X, U)) :
    a ∈ RingHom.ker (I.subschemeι.app U).hom ↔
      ∀ (V : X.affineOpens) (hV : (V : X.Opens) ≤ U), X.presheaf.map (homOfLE hV).op a ∈ I.ideal V
    := by
  -- restricting along `V ⊆ U` commutes with `ι^♯`
  have key (V : X.affineOpens) (hV : (V : X.Opens) ≤ U) :
      I.subschemeι.app V (X.presheaf.map (homOfLE hV).op a) =
        I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono hV)).op
          (I.subschemeι.app U a) := by
    rw [← CommRingCat.comp_apply, I.subschemeι.naturality, CommRingCat.comp_apply]
    -- the two inclusions `ι⁻¹ V ⟶ ι⁻¹ U` agree, as morphisms in a poset
    rfl
  refine ⟨fun ha V hV ↦ ?_, fun h ↦ RingHom.mem_ker.2 <| I.subscheme.IsSheaf.section_ext ?_⟩
  · rw [← ker_subschemeι_app, RingHom.mem_ker, key V hV, RingHom.mem_ker.1 ha, map_zero]
  · -- near each point of `ι⁻¹ U`, restrict to `ι⁻¹ V` for an affine open `V ⊆ U`
    intro y hy
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
    refine ⟨I.subschemeι ⁻¹ᵁ V, I.subschemeι.preimage_mono (U := V) hVU, hyV, ?_⟩
    rw [map_zero, ← key ⟨V, hV⟩ hVU, ← RingHom.mem_ker, ker_subschemeι_app]
    exact h ⟨V, hV⟩ hVU

/-- The kernels of `Γ(X, U) → Γ(V(I), ι⁻¹ U)` grow with the ideal sheaf `I`. -/
theorem ker_subschemeι_app_mono {I J : X.IdealSheafData} (h : I ≤ J) (U : X.Opens) :
    RingHom.ker (I.subschemeι.app U).hom ≤ RingHom.ker (J.subschemeι.app U).hom := fun a ha ↦
  (J.mem_ker_subschemeι_app_iff U a).2 fun V hV ↦ h V ((I.mem_ker_subschemeι_app_iff U a).1 ha V hV)

end AlgebraicGeometry.Scheme.IdealSheafData
