/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.Basic

/-!
# Mapping cylinders of C⋆-algebra homomorphisms

For a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` of C⋆-algebras, the mapping cylinder is
`Z_φ = {(a, f) ∈ A × C([0, 1], B) | φ a = f 1}`, the pullback of `φ` and evaluation at `1`. It
sits in the extension `0 → C_φ → Z_φ → B → 0`, where `C_φ = TauCeti.CStarMappingCone φ` is the
mapping cone (the paths `f` with `f 0 = 0`) and `Z_φ → B` is evaluation at `0`. The first
projection `Z_φ → A` is a `⋆`-homotopy equivalence, with homotopy inverse `a ↦ (a, φ a)` (constant
path), and evaluation at `0` is homotopic to `φ` composed with the first projection. So up to
homotopy, `C_φ → Z_φ → B` is the sequence `C_φ → A → B`. This is the route from half-exactness to
the exactness of `K_*(C_φ) → K_*(A) → K_*(B)`, in `Cone/MappingCone/Exact.lean`.

## Main declarations

* `TauCeti.CStarMappingCylinder φ`: the mapping cylinder, a C⋆-algebra.
* `TauCeti.CStarMappingCylinder.evalZero`, `ofCone`: evaluation at `0` and the inclusion of the
  mapping cone, with `ofCone_injective`, `evalZero_surjective`, the exactness
  `exact_ofCone_evalZero` and `mem_range_ofCone_iff`.
* `TauCeti.CStarMappingCylinder.const`: the section `a ↦ (a, φ a)` of the first projection.
* `TauCeti.CStarMappingCylinder.inr`: the map `f ↦ (0, t ↦ f (1 - t))` from the cone of `B`,
  with `evalZero_comp_inr` and `inr_comp_toCone`: it is a morphism from the cone
  extension of `B` to the mapping cylinder extension, and reverses the orientation of the
  suspension. Likewise `const_comp_eq_ofCone_comp_inl` makes `const` a morphism from the extension
  of a surjective `φ`.
* `TauCeti.CStarMappingCylinder.homotopy`, `fstHomotopyEquiv`: the first projection is a
  `⋆`-homotopy equivalence.
* `TauCeti.CStarMappingCylinder.evalHomotopy`: evaluation at `0` is homotopic to `φ` composed with
  the first projection.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 8.2.2 and Corollary 8.2.3.
-/

public section

noncomputable section

open Set unitInterval
open scoped CStarAlgebra

namespace TauCeti

/-- The mapping cylinder `Z_φ = {(a, f) ∈ A × C(unitInterval, B) | φ a = f 1}` of a
`⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B`: the pullback of `φ` and evaluation at `1`. -/
abbrev CStarMappingCylinder {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : Type _ :=
  CStarPullback φ (ContinuousMap.evalNonUnitalStarAlgHom ℂ B (1 : I))

namespace CStarMappingCylinder

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {φ : A →⋆ₙₐ[ℂ] B}

/-- The defining equation `φ a = f 1` of an element `(a, f)` of the mapping cylinder. -/
theorem apply_fst_eq (x : CStarMappingCylinder φ) : φ x.fst = x.snd 1 := by
  simpa using x.condition

variable (φ)

/-- Evaluation of the path coordinate at `0`, `Z_φ →⋆ₙₐ[ℂ] B`. -/
def evalZero : CStarMappingCylinder φ →⋆ₙₐ[ℂ] B :=
  (ContinuousMap.evalNonUnitalStarAlgHom ℂ B (0 : I)).comp (CStarPullback.sndHom _ _)

@[simp] theorem evalZero_apply (x : CStarMappingCylinder φ) : evalZero φ x = x.snd 0 := by
  simp [evalZero]

/-- The section `a ↦ (a, φ a)` of the first projection, with the constant path at `φ a`. -/
def const : A →⋆ₙₐ[ℂ] CStarMappingCylinder φ :=
  CStarPullback.lift _ _ (.id ℂ A) ((ContinuousMap.constNonUnitalStarAlgHom ℂ I B).comp φ)
    (NonUnitalStarAlgHom.ext fun _ => by simp)

@[simp] theorem fst_const_apply (a : A) : (const φ a).fst = a := by simp [const]

@[simp] theorem snd_const_apply (a : A) : (const φ a).snd = ContinuousMap.const I (φ a) := by
  simp [const]

@[simp] theorem fstHom_comp_const :
    (CStarPullback.fstHom _ _).comp (const φ) = .id ℂ A := by
  ext; simp

@[simp] theorem evalZero_comp_const : (evalZero φ).comp (const φ) = φ := by
  ext; simp

/-- The inclusion `C_φ →⋆ₙₐ[ℂ] Z_φ` of the mapping cone, the elements whose path vanishes at
`0`. -/
def ofCone : CStarMappingCone φ →⋆ₙₐ[ℂ] CStarMappingCylinder φ :=
  CStarPullback.map (.id ℂ A) CStarCone.toUnitIntervalMap (.id ℂ B)
    (NonUnitalStarAlgHom.ext fun _ => by simp) (NonUnitalStarAlgHom.ext fun f => by simp)

@[simp] theorem fst_ofCone_apply (x : CStarMappingCone φ) : (ofCone φ x).fst = x.fst := by
  simp [ofCone]

@[simp] theorem snd_ofCone_apply (x : CStarMappingCone φ) :
    (ofCone φ x).snd = CStarCone.toUnitIntervalMap x.snd := by
  simp [ofCone]

/-- The first projection of `Z_φ` restricts to the first projection of `C_φ`. -/
@[simp] theorem fstHom_comp_ofCone :
    (CStarPullback.fstHom _ _).comp (ofCone φ) = CStarPullback.fstHom φ CStarCone.evalOne := by
  ext; simp

theorem ofCone_injective : Function.Injective (ofCone φ) := fun x y h =>
  CStarPullback.ext (by simpa using congrArg CStarPullback.fst h)
    (CStarCone.toUnitIntervalMap_injective (by simpa using congrArg CStarPullback.snd h))

@[simp] theorem evalZero_comp_ofCone : (evalZero φ).comp (ofCone φ) = 0 := by
  ext x; simp

theorem evalZero_surjective : Function.Surjective (evalZero φ) := fun b =>
  ⟨CStarPullback.mk _ _ 0 ⟨fun t => (σ t : ℝ) • b, by fun_prop⟩ (by simp), by simp⟩

/-- **The mapping-cylinder extension.** `0 → C_φ → Z_φ → B → 0` is exact in the middle: an
element of `Z_φ` comes from the mapping cone exactly when its path vanishes at `0`. -/
theorem exact_ofCone_evalZero : Function.Exact (ofCone φ) (evalZero φ) := by
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := CStarCone.mem_range_toUnitIntervalMap_iff.2 (by simpa using hx)
    have hc : φ x.fst = CStarCone.evalOne g := by
      rw [← CStarCone.toUnitIntervalMap_apply_one, hg]
      exact apply_fst_eq x
    exact ⟨CStarPullback.mk _ _ x.fst g hc, CStarPullback.ext (by simp) (by simpa using hg)⟩
  · rintro ⟨y, rfl⟩
    simp

/-- An element of `Z_φ` comes from the mapping cone exactly when its path vanishes at `0`. -/
theorem mem_range_ofCone_iff {x : CStarMappingCylinder φ} :
    x ∈ range (ofCone φ) ↔ x.snd 0 = 0 := by
  rw [← exact_ofCone_evalZero φ x, evalZero_apply]

/-- The `⋆`-homomorphism `CStarCone B →⋆ₙₐ[ℂ] Z_φ`, `f ↦ (0, t ↦ f (1 - t))`, of the cone into the
mapping cylinder. The orientation is reversed because paths in the cone vanish at `0`, while those
of elements `(0, f)` of the mapping cylinder vanish at `1`. -/
def inr : CStarCone B →⋆ₙₐ[ℂ] CStarMappingCylinder φ :=
  CStarPullback.lift _ _ 0
    ((ContinuousMap.compNonUnitalStarAlgHom' ℂ B ⟨σ, continuous_symm⟩).comp
      CStarCone.toUnitIntervalMap)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp)

@[simp] theorem fst_inr_apply (f : CStarCone B) : (inr φ f).fst = 0 := by
  simp [inr]

@[simp] theorem snd_inr_apply (f : CStarCone B) :
    (inr φ f).snd = (CStarCone.toUnitIntervalMap f).comp ⟨σ, continuous_symm⟩ := by
  simp [inr]

@[simp] theorem fstHom_comp_inr : (CStarPullback.fstHom _ _).comp (inr φ) = 0 :=
  NonUnitalStarAlgHom.ext fun _ ↦ by simp

@[simp] theorem evalZero_comp_inr : (evalZero φ).comp (inr φ) = CStarCone.evalOne :=
  NonUnitalStarAlgHom.ext fun _ ↦ by simp

/-- On the suspension, `inr` is the inclusion `SB → C_φ → Z_φ` after reversal of the
orientation. -/
theorem inr_comp_toCone :
    (inr φ).comp CStarSuspension.toCone =
      (ofCone φ).comp ((CStarMappingCone.inr φ).comp
        (CStarSuspension.symmEquiv ℂ B).toNonUnitalStarAlgHom) :=
  NonUnitalStarAlgHom.ext fun f ↦ CStarPullback.ext (by simp) (by simp)

/-- On the image of a `⋆`-homomorphism `ι` with `φ ∘ ι = 0`, the section `const` is the inclusion of
the mapping cone. -/
theorem const_comp_eq_ofCone_comp_inl {J : Type*} [NonUnitalNonAssocSemiring J] [Module ℂ J]
    [StarAddMonoid J] (ι : J →⋆ₙₐ[ℂ] A)
    (h : φ.comp ι = 0) :
    (const φ).comp ι = (ofCone φ).comp (CStarPullback.inl CStarCone.evalOne ι h) :=
  NonUnitalStarAlgHom.ext fun a ↦ CStarPullback.ext (by simp) <| by
    ext
    simpa using DFunLike.congr_fun h a

/-- The reparametrization `(r, t) ↦ (1 - r) + r t` of the unit interval, which contracts every path
to its endpoint at `1` as `r` decreases to `0`. -/
private def contract : C(I × I, I) :=
  ⟨fun p => Set.Icc.convexComb 1 p.2 p.1, by fun_prop⟩

private theorem contract_apply (r t : I) : contract (r, t) = Set.Icc.convexComb 1 t r := (rfl)

/-- Reparametrization of the path coordinate by `t ↦ (1 - r) + r t`, a `⋆`-endomorphism of
`Z_φ`. -/
private def contractMap (r : I) : CStarMappingCylinder φ →⋆ₙₐ[ℂ] CStarMappingCylinder φ :=
  CStarPullback.map (.id ℂ A) (ContinuousMap.compNonUnitalStarAlgHom' ℂ B (contract.curry r))
    (.id ℂ B) (NonUnitalStarAlgHom.ext fun _ => by simp)
    (NonUnitalStarAlgHom.ext fun f => by simp [contract_apply, Set.Icc.convexComb_eq])

private theorem fst_contractMap_apply (r : I) (x : CStarMappingCylinder φ) :
    (contractMap φ r x).fst = x.fst := by
  simp [contractMap]

private theorem snd_contractMap_apply (r : I) (x : CStarMappingCylinder φ) (t : I) :
    (contractMap φ r x).snd t = x.snd (Set.Icc.convexComb 1 t r) := by
  simp [contractMap, contract_apply]

private theorem continuous_contractMap_apply (x : CStarMappingCylinder φ) :
    Continuous fun r => contractMap φ r x := by
  refine CStarPullback.continuous_iff.2 ⟨by simpa [fst_contractMap_apply] using continuous_const,
    ?_⟩
  convert ((x.snd.comp contract).curry).continuous using 1
  ext r t
  simp [snd_contractMap_apply, contract_apply]

/-- The homotopy from `const φ ∘ fst` to the identity of `Z_φ`, reparametrizing the path
coordinate by `t ↦ (1 - r) + r t`. -/
def homotopy : NonUnitalStarAlgHom.Homotopy ((const φ).comp (CStarPullback.fstHom _ _))
    (.id ℂ (CStarMappingCylinder φ)) where
  toHom := ContinuousMap.nonUnitalStarAlgHomOfPointwise
    (fun x => ⟨fun r => contractMap φ r x, continuous_contractMap_apply φ x⟩)
    fun r => ⟨contractMap φ r, fun _ => rfl⟩
  toHom_apply_zero x := CStarPullback.ext (by simp [fst_contractMap_apply]) <|
    ContinuousMap.ext fun t => by simpa [snd_contractMap_apply] using (apply_fst_eq x).symm
  toHom_apply_one x := CStarPullback.ext (by simp [fst_contractMap_apply]) <|
    ContinuousMap.ext fun t => by simp [snd_contractMap_apply]

@[simp] theorem fst_homotopy_toHom_apply (x : CStarMappingCylinder φ) (r : I) :
    ((homotopy φ).toHom x r).fst = x.fst := by
  simp [homotopy, fst_contractMap_apply]

@[simp] theorem snd_homotopy_toHom_apply (x : CStarMappingCylinder φ) (r t : I) :
    ((homotopy φ).toHom x r).snd t = x.snd (Set.Icc.convexComb 1 t r) := by
  simp [homotopy, snd_contractMap_apply]

/-- **The mapping cylinder is homotopy equivalent to the domain.** The first projection
`Z_φ → A` is a `⋆`-homotopy equivalence with homotopy inverse `const φ`. -/
def fstHomotopyEquiv : StarHomotopyEquiv (CStarMappingCylinder φ) A where
  toFun := CStarPullback.fstHom _ _
  invFun := const φ
  left_inv := (homotopy φ).homotopic
  right_inv := by rw [fstHom_comp_const]; exact .refl (.id ℂ A)

@[simp] theorem fstHomotopyEquiv_toFun :
    (fstHomotopyEquiv φ).toFun = CStarPullback.fstHom _ _ := by
  simp [fstHomotopyEquiv]

@[simp] theorem fstHomotopyEquiv_invFun : (fstHomotopyEquiv φ).invFun = const φ := by
  simp [fstHomotopyEquiv]

/-- Evaluation at `0` is homotopic to `φ` composed with the first projection, through evaluation
of the path coordinate at `t`. -/
def evalHomotopy :
    NonUnitalStarAlgHom.Homotopy (evalZero φ) (φ.comp (CStarPullback.fstHom _ _)) where
  toHom := CStarPullback.sndHom _ _
  toHom_apply_zero _ := by simp
  toHom_apply_one x := by simpa using (apply_fst_eq x).symm

@[simp] theorem evalHomotopy_toHom_apply (x : CStarMappingCylinder φ) (t : I) :
    (evalHomotopy φ).toHom x t = x.snd t := by
  simp [evalHomotopy]

end CStarMappingCylinder

end TauCeti
