/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Pullback of finite locally free sheaves of modules

Let `(f, φ)` be a morphism of ringed spaces from `Y` to `X`, and let `G` be a sheaf of
`𝒪_X`-modules. If `s` is a local basis of `G` over an open set `U`, then the images of the `s i`
under the unit `G ⟶ f_* f^* G` form a local basis of `f^* G` over `f⁻¹ U`
(`SheafOfModules.IsLocalBasis.pullback`). This is checked on stalks, where `f^* G` is the
extension of scalars of `G` along `𝒪_{X,f(y)} → 𝒪_{Y,y}`. Hence the pullback of a finite locally
free sheaf is finite locally free (`TauCeti.SheafOfModules.isFiniteLocallyFree_pullback`), and a
free stalk of `G` and the corresponding stalk of `f^* G` have the same rank
(`TauCeti.SheafOfModules.finrank_stalk_pullback`).

Pullback also preserves the short exact sequences of `𝒪_X`-modules whose last term is finite locally
free (`TauCeti.SheafOfModules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃`). No flatness of
`(f, φ)` is assumed.

## References

* The Stacks Project, *Sheaves of Modules*, Tag 01C6.
-/

public section

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open SheafOfModules (IsLocalBasis free_stalk_of_isFiniteLocallyFree isFiniteLocallyFree
  isFiniteLocallyFree_iff_forall_exists_isLocalBasis pullback)
open scoped TensorProduct

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- The images of a local basis `s` of `G` over `U` under the unit `G ⟶ f_* f^* G` form a local
basis of `f^* G` over `f⁻¹ U`. -/
theorem _root_.SheafOfModules.IsLocalBasis.pullback {G : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    {I : Type*} [Fintype I] {U : Opens X} {s : I → G.val.obj (op U)}
    (hs : IsLocalBasis (C := Opens X) (R := 𝒪X) G s) :
    IsLocalBasis (C := Opens Y) (R := 𝒪Y) (X := (Opens.map f).obj U) ((pullback φ).obj G)
      fun k ↦ pullbackUnitApp φ G U (s k) :=
  .of_basis_stalk
    (fun y hy ↦
      letI := stalkAlgebra φ y
      (Algebra.TensorProduct.basis _ (hs.stalkBasis (f y) hy)).map (pullbackStalkEquiv φ G y))
    fun y hy k ↦ by
      let := stalkAlgebra φ y
      -- the basis of the stalk of `f^* G` consists of the images of the elements `1 ⊗ (s k)_{f(y)}`
      have hy' : f y ∈ U := hy
      have h₁ : Algebra.TensorProduct.basis ↑(stalk (C := CommRingCat.{u}) 𝒪Y.obj y)
          (hs.stalkBasis (f y) hy') k = 1 ⊗ₜ germ G.val.presheaf U (f y) hy' (s k) := by
        rw [Algebra.TensorProduct.basis_apply, IsLocalBasis.stalkBasis_apply]
      refine (Module.Basis.map_apply _ _ k).trans
        ((congrArg (pullbackStalkEquiv φ G y) h₁).trans ?_)
      exact (pullbackStalkEquiv_tmul_germ φ G y 1 U hy (s k)).trans (one_smul _ _)

/-- **The rank of the stalks of a pullback.** If the stalk of `G` at `f y` is free, the stalk of
`f^* G` at `y` has the same rank, provided that `𝒪_{Y,y}` is not the zero ring. -/
theorem finrank_stalk_pullback (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) (y : Y)
    [Nontrivial ↑(stalk (C := CommRingCat.{u}) 𝒪Y.obj y)]
    [Module.Free ↑(stalk (C := CommRingCat.{u}) 𝒪X.obj (f y)) ↑(stalk G.val.presheaf (f y))] :
    Module.finrank ↑(stalk (C := CommRingCat.{u}) 𝒪Y.obj y)
        ↑(stalk ((pullback φ).obj G).val.presheaf y) =
      Module.finrank ↑(stalk (C := CommRingCat.{u}) 𝒪X.obj (f y)) ↑(stalk G.val.presheaf (f y)) :=
  letI := stalkAlgebra φ y
  have : Nontrivial ↑(stalk (C := CommRingCat.{u}) 𝒪X.obj (f y)) :=
    (algebraMap _ ↑(stalk (C := CommRingCat.{u}) 𝒪Y.obj y)).domain_nontrivial
  (pullbackStalkEquiv φ G y).finrank_eq.symm.trans Module.finrank_baseChange

/-- **The pullback of a finite locally free sheaf is finite locally free**, along any morphism of
ringed spaces. -/
theorem isFiniteLocallyFree_pullback {G : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (hG : isFiniteLocallyFree (ringCatSheaf 𝒪X) G) :
    isFiniteLocallyFree (ringCatSheaf 𝒪Y) ((pullback φ).obj G) :=
  (isFiniteLocallyFree_iff_forall_exists_isLocalBasis _).mpr fun y ↦
    let ⟨U, hy, I, _, _, hs⟩ :=
      (isFiniteLocallyFree_iff_forall_exists_isLocalBasis G).mp hG (f y)
    ⟨(Opens.map f).obj U, hy, I, inferInstance, _, hs.pullback φ⟩

/-- The pullback of a short exact sequence `0 → G₁ → G₂ → G₃ → 0` of `𝒪_X`-modules with `G₃` finite
locally free is short exact, along any morphism of ringed spaces. -/
theorem shortExact_map_pullback_of_isFiniteLocallyFree_X₃
    {S : ShortComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X))} (hS : S.ShortExact)
    (h : isFiniteLocallyFree (ringCatSheaf 𝒪X) S.X₃) : (S.map (pullback φ)).ShortExact :=
  shortExact_map_pullback_of_flat_X₃ φ hS fun y ↦
    have := free_stalk_of_isFiniteLocallyFree h (f y)
    inferInstance

end SheafOfModules

end

end TauCeti
