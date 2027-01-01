/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure

/-!
# Subcoalgebras of the coordinate ring of a split extension

Let `L` be a split extension of a finite group `Γ` by an affine group `N` in the sense of
`TauCeti.ConstantGroup.IsSplitExtension`, with coordinate rings `C` and `D`. For a submodule `S` of
`D` let `cosetSubmodule f s S` be the submodule of all functions `x` on `L` such that the function
`n ↦ x (n * γ)` on `N` lies in `S` for all `γ` in `Γ`. As a module it is the sum of copies of `S`
indexed by `Γ`. If `S` is a subcoalgebra which is stable under the action of `Γ` on `D`, then it is
a subcoalgebra of `C`.

## Main definitions

* `TauCeti.ConstantGroup.cosetSubmodule`: the submodule of `C` given by `S`.
* `TauCeti.ConstantGroup.cosetSubmoduleEquiv`: it is isomorphic to `Γ → S`.

## Main results

* `TauCeti.ConstantGroup.exists_fg_le_cosetSubmodule`: every finitely generated submodule of `C`
  lies in `cosetSubmodule f s S` for a finitely generated `S`.
* `TauCeti.ConstantGroup.mem_range_map_subtype_cosetSubmodule_iff`: a function on `L` with values in
  a module comes from `cosetSubmodule f s S` if its restrictions to the `N * s γ` come from `S`.
* `TauCeti.ConstantGroup.IsSplitExtension.comul_mem_range_mapIncl_cosetSubmodule`: the
  comultiplication of `C` restricts to `cosetSubmodule f s S`, if `S` is a subcoalgebra which is
  stable under `Γ`.
* `TauCeti.ConstantGroup.IsSplitExtension.exists_split_range_eq_cosetSubmodule`: if `S` is a split
  finite projective subcoalgebra, then so is `cosetSubmodule f s S`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 and I.3.
-/

public section

open Coalgebra TensorProduct WithConv

universe u

namespace TauCeti.ConstantGroup

section CosetSubmodule

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D]

/-- The functions `x` on `L` such that the function `n ↦ x (n * s γ)` on `N` lies in `S` for all
`γ`. Here `f : C → D` is the restriction of functions from `L` to `N`. -/
noncomputable def cosetSubmodule (f : C →ₐc[R] D) (s : Γ → WithConv (C →ₐ[R] R))
    (S : Submodule R D) : Submodule R C :=
  ⨅ γ, S.comap (f.restrictMulRight (s γ)).toLinearMap

variable {f : C →ₐc[R] D} {s : Γ → WithConv (C →ₐ[R] R)} {S T : Submodule R D}

/-- The defining property of `cosetSubmodule`. -/
@[simp]
theorem mem_cosetSubmodule {x : C} :
    x ∈ cosetSubmodule f s S ↔ ∀ γ, f.restrictMulRight (s γ) x ∈ S := by
  simp [cosetSubmodule]

/-- The submodule `cosetSubmodule f s S` is monotone in `S`. -/
theorem cosetSubmodule_mono (h : S ≤ T) : cosetSubmodule f s S ≤ cosetSubmodule f s T :=
  fun _ hx ↦ mem_cosetSubmodule.mpr fun γ ↦ h (mem_cosetSubmodule.mp hx γ)

/-- All functions on `L` restrict to functions on the translates of `N`. -/
@[simp]
theorem cosetSubmodule_top : cosetSubmodule f s ⊤ = ⊤ := by
  ext
  simp

variable (f s) in
/-- Every finitely generated module of functions on `L` lies in `cosetSubmodule f s S` for a
finitely generated `S`, since its translates lie in one finitely generated module. -/
theorem exists_fg_le_cosetSubmodule {N : Submodule R C} (hN : N.FG) :
    ∃ S : Submodule R D, S.FG ∧ N ≤ cosetSubmodule f s S := by
  obtain ⟨t, rfl⟩ := hN
  obtain ⟨M, hM, ht⟩ := exists_finite_submodule_left_of_setFinite (comul (R := R) '' (t : Set C))
    (t.finite_toSet.image _)
  refine ⟨M.map (f : C →ₐ[R] D).toLinearMap, (Module.Finite.iff_fg.mp hM).map _,
    Submodule.span_le.mpr fun x hx ↦ mem_cosetSubmodule.mpr fun γ ↦ ?_⟩
  obtain ⟨y, hy⟩ := ht ⟨x, hx, rfl⟩
  rw [f.restrictMulRight_apply, HopfAlgebra.rightTranslationAlgHom_apply_eq_tensorComponent, ← hy,
    LinearMap.tensorComponent_rTensor]
  exact Submodule.mem_map_of_mem (SetLike.coe_mem _)

variable (S) in
/-- If the points `s γ` are a right transversal of `N` in `L`, then `cosetSubmodule f s S` is the
module of families of elements of `S` indexed by `Γ`. -/
noncomputable def cosetSubmoduleEquiv (hs : f.IsRightTransversal s) :
    cosetSubmodule f s S ≃ₗ[R] (Γ → S) where
  toFun x γ := ⟨f.restrictMulRight (s γ) x, mem_cosetSubmodule.mp x.property γ⟩
  map_add' x y := by
    ext
    simp
  map_smul' r x := by
    ext
    simp
  invFun y := ⟨hs.algEquiv.symm fun γ ↦ y γ, mem_cosetSubmodule.mpr fun γ ↦ by simp⟩
  left_inv x := Subtype.ext <| hs.algEquiv.injective <| funext fun γ ↦ by simp
  right_inv y := by
    ext
    simp

/-- The component of `cosetSubmoduleEquiv` at `γ` is `n ↦ x (n * s γ)`. -/
@[simp]
theorem coe_cosetSubmoduleEquiv_apply (hs : f.IsRightTransversal s) (x : cosetSubmodule f s S)
    (γ : Γ) : (cosetSubmoduleEquiv S hs x γ : D) = f.restrictMulRight (s γ) x :=
  (rfl)

/-- The function on `L` with components `y γ` is `n * s γ ↦ y γ n`. -/
@[simp]
theorem coe_cosetSubmoduleEquiv_symm_apply (hs : f.IsRightTransversal s) (y : Γ → S) :
    ((cosetSubmoduleEquiv S hs).symm y : C) = hs.algEquiv.symm fun γ ↦ (y γ : D) :=
  (rfl)

/-- If `S` is a retract of the module of functions on `N`, then `cosetSubmodule f s S` is a retract
of the module of functions on `L`. -/
noncomputable def cosetSubmoduleRetraction (hs : f.IsRightTransversal s) (r : D →ₗ[R] S) :
    C →ₗ[R] cosetSubmodule f s S :=
  (cosetSubmoduleEquiv S hs).symm.toLinearMap ∘ₗ r.compLeft Γ ∘ₗ hs.algEquiv.toLinearMap

/-- The restriction of the projection of `x` to `N * s γ` is the projection of the restriction
of `x`. -/
@[simp]
theorem restrictMulRight_cosetSubmoduleRetraction (hs : f.IsRightTransversal s) (r : D →ₗ[R] S)
    (x : C) (γ : Γ) : f.restrictMulRight (s γ) (cosetSubmoduleRetraction hs r x) =
      r (f.restrictMulRight (s γ) x) := by
  simp [cosetSubmoduleRetraction]

/-- The map `cosetSubmoduleRetraction` is a retraction if `r` is one. -/
theorem cosetSubmoduleRetraction_apply_coe (hs : f.IsRightTransversal s) {r : D →ₗ[R] S}
    (hr : ∀ y : S, r y = y) (x : cosetSubmodule f s S) : cosetSubmoduleRetraction hs r x = x :=
  Subtype.ext <| hs.algEquiv.injective <| funext fun γ ↦ by
    simpa using congrArg Subtype.val (hr ⟨_, mem_cosetSubmodule.mp x.property γ⟩)

/-- An element of `X ⊗ C`, that is, a function on `L` with values in `X`, lies in the image of
`X' ⊗ cosetSubmodule f s S`, for a linear map `p : X' → X`, if and only if its restrictions to all
`N * s γ` lie in the image of `X' ⊗ S`. -/
theorem mem_range_map_subtype_cosetSubmodule_iff [Finite Γ] (hs : f.IsRightTransversal s)
    {X X' : Type*} [AddCommMonoid X] [Module R X] [AddCommMonoid X'] [Module R X']
    (p : X' →ₗ[R] X) {t : X ⊗[R] C} :
    t ∈ LinearMap.range (map p (cosetSubmodule f s S).subtype) ↔
      ∀ γ, (f.restrictMulRight (s γ)).toLinearMap.lTensor X t ∈
        LinearMap.range (map p S.subtype) := by
  classical
  let := Fintype.ofFinite Γ
  let e := (cosetSubmoduleEquiv S hs).lTensor X' ≪≫ₗ piRight R R X' fun _ : Γ ↦ S
  have he (z) (γ : Γ) : (f.restrictMulRight (s γ)).toLinearMap.lTensor X
      (map p (cosetSubmodule f s S).subtype z) = map p S.subtype (e z γ) := by
    induction z with
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul x y => simp [e]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl⟩ γ
    exact ⟨_, (he z γ).symm⟩
  · choose u hu using h
    exact ⟨e.symm u, hs.tensor_ext fun γ ↦ by rw [he, LinearEquiv.apply_symm_apply, hu]⟩
end CosetSubmodule

/-- **Subcoalgebras of the coordinate ring of a split extension.** Let `S` be a subcoalgebra of the
coordinate ring of `N` which is stable under `Γ`. Then the functions on `L` whose restrictions to
all translates of `N` lie in `S` form a subcoalgebra. -/
theorem IsSplitExtension.comul_mem_range_mapIncl_cosetSubmodule {R C D Γ : Type*} [CommSemiring R]
    [CommSemiring C] [HopfAlgebra R C] [CommSemiring D] [Bialgebra R D] [Group Γ] [Finite Γ]
    {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
    (h : IsSplitExtension f s ρ) {S : Submodule R D} (hρ : ∀ γ, S ≤ S.comap (ρ γ))
    (hS : ∀ y ∈ S, comul (R := R) y ∈ LinearMap.range (mapIncl S S)) {x : C}
    (hx : x ∈ cosetSubmodule f s S) :
    comul (R := R) x ∈
      LinearMap.range (mapIncl (cosetSubmodule f s S) (cosetSubmodule f s S)) := by
  have hs := h.isRightTransversal
  refine (mem_range_map_subtype_cosetSubmodule_iff hs _).mpr fun δ ↦ ?_
  -- The same criterion for the first factor, after exchanging the factors.
  obtain ⟨u, hu⟩ := (mem_range_map_subtype_cosetSubmodule_iff (S := S) hs S.subtype
      (t := TensorProduct.comm R C D ((f.restrictMulRight (s δ)).toLinearMap.lTensor C
        (comul x)))).mpr fun γ ↦ by
    obtain ⟨t, ht⟩ := hS _ (mem_cosetSubmodule.mp hx (γ * δ))
    have hγ : ρ γ⁻¹ ∘ₗ ρ γ = LinearMap.id := LinearMap.ext (ρ.inv_self_apply γ)
    refine ⟨TensorProduct.comm R S S (((ρ γ⁻¹).restrict (hρ γ⁻¹)).lTensor S t), ?_⟩
    rw [TensorProduct.map_comm, LinearMap.lTensor_def D, TensorProduct.map_comm]
    congr 1
    rw [LinearMap.map_lTensor, LinearMap.subtype_comp_restrict, LinearMap.domRestrict,
      ← LinearMap.lTensor_map, ← mapIncl, ht, ← h.map_restrictMulRight_comul, LinearMap.lTensor_map,
      ← LinearMap.comp_assoc, hγ, LinearMap.map_lTensor]
  refine ⟨TensorProduct.comm R S _ u, ?_⟩
  rw [TensorProduct.map_comm, hu, ← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]
/-- **Split finite subcoalgebras of the coordinate ring of a split extension.** Let `i : E → D` be
a coalgebra map with a linear retraction into the coordinate ring of `N`, where `E` is finite and
projective over `R`. If its image `S` is stable under `Γ`, then `cosetSubmodule f s S` is the image
of a coalgebra map with the same properties into the coordinate ring of `L`. -/
theorem IsSplitExtension.exists_split_range_eq_cosetSubmodule {R D E Γ : Type*} {C : Type u}
    [CommRing R] [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C] [CommSemiring D]
    [Bialgebra R D] [Group Γ] [Finite Γ] {f : C →ₐc[R] D}
    {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
    [AddCommMonoid E] [Module R E] [Coalgebra R E] [Module.Finite R E]
    [Module.Projective R E] {i : E →ₗc[R] D} {r : D →ₗ[R] E} (hr : Function.LeftInverse r i)
    (hρ : ∀ γ, LinearMap.range i.toLinearMap ≤ (LinearMap.range i.toLinearMap).comap (ρ γ)) :
    ∃ (E' : Type u) (_ : AddCommMonoid E') (_ : Module R E') (_ : Coalgebra R E')
      (_ : Module.Finite R E') (_ : Module.Projective R E') (j : E' →ₗc[R] C) (r' : C →ₗ[R] E'),
      Function.LeftInverse r' j ∧
        LinearMap.range j.toLinearMap = cosetSubmodule f s (LinearMap.range i.toLinearMap) := by
  let S := LinearMap.range i.toLinearMap
  let e : E ≃ₗ[R] S := .ofLeftInverse hr
  have hrS (y : S) : (e.toLinearMap ∘ₗ r) y = y := e.apply_symm_apply y
  have hS (y : D) (hy : y ∈ S) : comul (R := R) y ∈ LinearMap.range (mapIncl S S) := by
    obtain ⟨x, rfl⟩ := hy
    refine ⟨map e.toLinearMap e.toLinearMap (comul x), ?_⟩
    rw [mapIncl, TensorProduct.map_map, show S.subtype ∘ₗ e.toLinearMap = i.toLinearMap from rfl]
    exact CoalgHomClass.map_comp_comul_apply i x
  let B : Subcoalgebra R C := .ofSubmodule (cosetSubmodule f s S) fun x hx ↦
    h.comul_mem_range_mapIncl_cosetSubmodule hρ hS hx
  let eB : B.toSubmodule ≃ₗ[R] (Γ → E) :=
    cosetSubmoduleEquiv S h.isRightTransversal ≪≫ₗ .piCongrRight fun _ ↦ e.symm
  have : Module.Finite R B.toSubmodule := .equiv eB.symm
  have : Module.Projective R B.toSubmodule := .of_equiv eB.symm
  refine ⟨B.toSubmodule, _, _, B.coalgebra, ‹_›, ‹_›, B.subtypeCoalgHom,
    cosetSubmoduleRetraction h.isRightTransversal (e.toLinearMap ∘ₗ r),
    fun x ↦ ?_, ?_⟩
  · rw [B.subtypeCoalgHom_apply]
    exact cosetSubmoduleRetraction_apply_coe h.isRightTransversal hrS x
  · exact (congrArg LinearMap.range (LinearMap.ext B.subtypeCoalgHom_apply)).trans
      B.toSubmodule.range_subtype

end TauCeti.ConstantGroup
