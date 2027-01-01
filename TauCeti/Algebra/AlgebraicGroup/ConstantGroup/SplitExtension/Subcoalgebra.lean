/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RightTransversal.CosetSubmodule
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Subcoalgebras of the coordinate ring of a split extension

Let `L` be a split extension of a finite group `Γ` by an affine group `N` in the sense of
`TauCeti.ConstantGroup.IsSplitExtension`, with coordinate rings `C` and `D`. For a submodule `S` of
`D` the submodule `f.cosetSubmodule s S` of `C` (`BialgHom.cosetSubmodule`) consists of the
functions `x` on `L` such that the function `n ↦ x (n * γ)` on `N` lies in `S` for all `γ` in `Γ`.
If `S` is a subcoalgebra which is stable under the action of `Γ` on `D`, then this is a subcoalgebra
of `C`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.comul_mem_range_mapIncl_cosetSubmodule`: the
  comultiplication of `C` restricts to `f.cosetSubmodule s S`, if `S` is a subcoalgebra which is
  stable under `Γ`.
* `TauCeti.ConstantGroup.IsSplitExtension.exists_split_range_eq_cosetSubmodule`: if `S` is a split
  finite projective subcoalgebra which is stable under `Γ`, then `f.cosetSubmodule s S` is a split
  finite projective subcoalgebra.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 and I.3.
-/

public section

open BialgHom Coalgebra TensorProduct WithConv

universe u

namespace TauCeti.ConstantGroup.IsSplitExtension

/-- **Subcoalgebras of the coordinate ring of a split extension.** Let `S` be a subcoalgebra of the
coordinate ring of `N` which is stable under `Γ`. Then the functions on `L` whose restrictions to
all translates of `N` lie in `S` form a subcoalgebra. -/
theorem comul_mem_range_mapIncl_cosetSubmodule {R C D Γ : Type*} [CommSemiring R]
    [CommSemiring C] [HopfAlgebra R C] [CommSemiring D] [Bialgebra R D] [Group Γ] [Finite Γ]
    {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
    (h : IsSplitExtension f s ρ) {S : Submodule R D} (hρ : ∀ γ, S ≤ S.comap (ρ γ))
    (hS : ∀ y ∈ S, comul (R := R) y ∈ LinearMap.range (mapIncl S S)) {x : C}
    (hx : x ∈ f.cosetSubmodule s S) :
    comul (R := R) x ∈
      LinearMap.range (mapIncl (f.cosetSubmodule s S) (f.cosetSubmodule s S)) := by
  have hs := h.isRightTransversal
  refine (hs.mem_range_map_subtype_cosetSubmodule_iff_forall_lTensor _).mpr fun δ ↦
    (hs.mem_range_map_subtype_cosetSubmodule_iff_forall_rTensor _).mpr fun γ ↦ ?_
  have hγ : ρ γ⁻¹ ∘ₗ ρ γ = LinearMap.id := LinearMap.ext (ρ.inv_self_apply γ)
  -- The restriction of the comultiplication of `x` to `N * s γ` and `N * s δ` is the twist by `γ⁻¹`
  -- of the comultiplication of `n ↦ x (n * s (γ * δ))`.
  have key := lTensor_mem_range_map (q' := S.subtype)
    (by simpa only [Submodule.range_subtype] using Submodule.map_le_iff_le_comap.mpr (hρ γ⁻¹))
    (hS _ (mem_cosetSubmodule.mp hx (γ * δ)))
  rw [← h.map_restrictMulRight_comul, LinearMap.lTensor_map, ← LinearMap.comp_assoc, hγ,
    LinearMap.id_comp] at key
  rwa [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

/-- **Split finite subcoalgebras of the coordinate ring of a split extension.** Let `i : E → D` be
a coalgebra map with a linear retraction into the coordinate ring of `N`, where `E` is finite and
projective over `R`. If its image `S` is stable under `Γ`, then `f.cosetSubmodule s S` is the image
of a coalgebra map with the same properties into the coordinate ring of `L`. -/
theorem exists_split_range_eq_cosetSubmodule {R D E Γ : Type*} {C : Type u}
    [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D] [Bialgebra R D]
    [Group Γ] [Finite Γ] {f : C →ₐc[R] D}
    {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
    [AddCommMonoid E] [Module R E] [Coalgebra R E] [Module.Finite R E]
    [Module.Projective R E] {i : E →ₗc[R] D} {r : D →ₗ[R] E} (hr : Function.LeftInverse r i)
    (hρ : ∀ γ, LinearMap.range i.toLinearMap ≤ (LinearMap.range i.toLinearMap).comap (ρ γ)) :
    ∃ (E' : Type u) (_ : AddCommMonoid E') (_ : Module R E') (_ : Coalgebra R E')
      (_ : Module.Finite R E') (_ : Module.Projective R E') (j : E' →ₗc[R] C) (r' : C →ₗ[R] E'),
      Function.LeftInverse r' j ∧
        LinearMap.range j.toLinearMap = f.cosetSubmodule s (LinearMap.range i.toLinearMap) := by
  let S := LinearMap.range i.toLinearMap
  let e : E ≃ₗ[R] S := .ofLeftInverse hr
  have hrS (y : S) : (e.toLinearMap ∘ₗ r) y = y := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← LinearEquiv.eq_symm_apply,
      LinearEquiv.ofLeftInverse_symm_apply]
  have hiS : ((⊤ : Subcoalgebra R E).map i).toSubmodule = S := Subcoalgebra.map_top_toSubmodule i
  have hS : ∀ y ∈ S, comul (R := R) y ∈ LinearMap.range (mapIncl S S) :=
    hiS ▸ fun _ hy ↦ ((⊤ : Subcoalgebra R E).map i).comul_mem hy
  let B : Subcoalgebra R C := .ofSubmodule (f.cosetSubmodule s S) fun x hx ↦
    h.comul_mem_range_mapIncl_cosetSubmodule hρ hS hx
  let eB : B.toSubmodule ≃ₗ[R] (Γ → E) :=
    h.isRightTransversal.cosetSubmoduleEquiv S ≪≫ₗ .piCongrRight fun _ ↦ e.symm
  have : Module.Finite R B.toSubmodule := .equiv eB.symm
  have : Module.Projective R B.toSubmodule := .of_equiv eB.symm
  let p : C →ₗ[R] B.toSubmodule :=
    h.isRightTransversal.cosetSubmoduleRetraction (e.toLinearMap ∘ₗ r)
  have hp : Function.LeftInverse p B.toSubmodule.subtype :=
    h.isRightTransversal.cosetSubmoduleRetraction_apply_coe hrS
  -- The retraction makes the inclusions of the tensor square and of the tensor cube injective.
  have h₂ := leftInverse_map hp hp
  have h₃ := leftInverse_map hp h₂
  refine ⟨B.toSubmodule, _, _, B.coalgebraOfInjective h₂.injective h₃.injective, ‹_›, ‹_›,
    B.subtypeCoalgHomOfInjective h₂.injective h₃.injective, p, fun x ↦ ?_, ?_⟩
  · rw [B.subtypeCoalgHomOfInjective_apply]
    exact hp x
  · exact (congrArg LinearMap.range (LinearMap.ext
      (B.subtypeCoalgHomOfInjective_apply h₂.injective h₃.injective))).trans
        B.toSubmodule.range_subtype

end TauCeti.ConstantGroup.IsSplitExtension
