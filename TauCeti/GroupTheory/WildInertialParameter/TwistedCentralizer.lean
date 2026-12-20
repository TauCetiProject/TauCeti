/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.GroupTheory.WildInertialParameter.Basic

import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Twisted centralizers of wild inertial parameters

Let `π : L →* W` be a homomorphism of groups, `P` a normal subgroup of `W` and `ρ : P →* L` a
homomorphism. The **twisted centralizer** of `ρ` is the subgroup of the `x ∈ L` with

`x * ρ (w⁻¹ * p * w) * x⁻¹ = ρ p` for all `p ∈ P`, where `w = π x`,

equivalently `x * ρ p * x⁻¹ = ρ (w * p * w⁻¹)`: conjugation by `x` intertwines `ρ` with its twist
by conjugation by `π x` on `P`. For `L = G^∨ ⋊ W_F` and `P = P_F` the wild inertia subgroup of the
Weil group, this is the group `C_{ᴸG}(ρ)` of Kurinczuk, Skodlerack and Stevens, whose centre enters
the definition of the wild enhancement group `S_ρ`.

The twisted centralizer is defined from `ρ` alone, but its structure is read off from any section
`φ : W →* L` of `π` extending `ρ`, that is, when `ρ` is a wild inertial parameter
(`TauCeti.WildInertialParameter`):

* the values of `φ` lie in the twisted centralizer, so its projection to `W` is surjective;
* the elements over `1` are the centralizer `C(ρ)` of the image of `ρ` in the kernel of `π`;
* hence the twisted centralizer is an extension of `W` by `C(ρ)`, split by `φ`, and so is
  isomorphic to the semidirect product `C(ρ) ⋊ W` for the action of `w` by conjugation by `φ w`.

Only this splitting, not the subgroup, depends on `φ`. The twisted centralizer is generally not
the ordinary centralizer of `ρ(P)` in `L`: for `L = H ⋊[α] W` and `ρ = inr ∘ P.subtype` it consists
of the `x` whose first coordinate is fixed by `α(P)`, so it is all of `L` when `P` acts trivially,
although `inr w` commutes with `inr p` only when `w` and `p` commute.

## Main definitions

* `MonoidHom.twistedCentralizer ρ π`: the twisted centralizer of `ρ : P →* L` for `π : L →* W`.
* `TauCeti.WildInertialParameter.twistedCentralizerExtension`: for a wild inertial parameter, the
  twisted centralizer as an extension of `W` by `C(ρ)`.
* `TauCeti.WildInertialParameter.twistedCentralizerSplitting`: its splitting by a section `φ`
  extending `ρ`.
* `TauCeti.WildInertialParameter.twistedCentralizerMulEquiv`: the resulting isomorphism
  `C(ρ) ⋊ W ≃* C_L(ρ)`, `(c, w) ↦ c * φ w`.

## Main results

* `MonoidHom.twistedCentralizer_inf_ker`: the elements of the twisted centralizer over `1` are the
  centralizer of the image of `ρ` in the kernel of `π`.
* `MonoidHom.apply_mem_twistedCentralizer` and `MonoidHom.map_twistedCentralizer_eq_top`: a
  section extending `ρ` takes values in the twisted centralizer, which therefore projects onto
  `W`.
* `MonoidHom.mem_twistedCentralizer_inr_comp_subtype_iff`: the twisted centralizer of
  `inr ∘ P.subtype` in `H ⋊[α] W`.

* `TauCeti.WildInertialParameter.map_center_twistedCentralizer`: when `W` has trivial centre,
  the centre of the twisted centralizer inside `L` is the centre of `C(ρ)` fixed by `φ(W)`.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

open SemidirectProduct

namespace MonoidHom

variable {L W : Type*} [Group L] [Group W] {P : Subgroup W} [P.Normal]

/-- The **twisted centralizer** of `ρ : P →* L` for `π : L →* W`: the subgroup of the `x : L`
with `x * ρ p * x⁻¹ = ρ (π x * p * (π x)⁻¹)` for every `p ∈ P`, equivalently
`x * ρ ((π x)⁻¹ * p * π x) * x⁻¹ = ρ p` (`MonoidHom.mem_twistedCentralizer_iff_conj_inv`). -/
def twistedCentralizer (ρ : P →* L) (π : L →* W) : Subgroup L where
  carrier := {x | ∀ p : P, x * ρ p * x⁻¹ = ρ (MulAut.conjNormal (π x) p)}
  one_mem' p := by simp
  mul_mem' {x y} hx hy p := by
    rw [map_mul, map_mul, MulAut.mul_apply, ← hx, ← hy]
    group
  inv_mem' {x} hx p := by
    have h := hx ((MulAut.conjNormal (π x))⁻¹ p)
    rw [MulAut.apply_inv_self] at h
    rw [map_inv, map_inv, ← h]
    group

variable {ρ : P →* L} {π : L →* W} {x : L}

theorem mem_twistedCentralizer :
    x ∈ ρ.twistedCentralizer π ↔ ∀ p : P, x * ρ p * x⁻¹ = ρ (MulAut.conjNormal (π x) p) :=
  Iff.rfl

/-- Membership in the twisted centralizer in the form `x ρ(w⁻¹ p w) x⁻¹ = ρ(p)`, with `w = π x`. -/
theorem mem_twistedCentralizer_iff_conj_inv :
    x ∈ ρ.twistedCentralizer π ↔ ∀ p : P, x * ρ (MulAut.conjNormal (π x)⁻¹ p) * x⁻¹ = ρ p := by
  refine ⟨fun hx p ↦ ?_, fun hx p ↦ ?_⟩
  · rw [hx, map_inv, MulAut.apply_inv_self]
  · rw [← hx (MulAut.conjNormal (π x) p), map_inv, MulAut.inv_apply_self]

/-- The elements of the twisted centralizer over `1` are the elements of the kernel of `π`
centralizing the image of `ρ`. -/
theorem twistedCentralizer_inf_ker :
    ρ.twistedCentralizer π ⊓ π.ker = Subgroup.centralizer (Set.range ρ) ⊓ π.ker := by
  ext x
  simp only [Subgroup.mem_inf, mem_twistedCentralizer, mem_ker, Subgroup.mem_centralizer_iff,
    Set.forall_mem_range]
  refine and_congr_left fun hx ↦ forall_congr' fun p ↦ ?_
  rw [hx, map_one, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]

theorem centralizer_inf_ker_le_twistedCentralizer :
    Subgroup.centralizer (Set.range ρ) ⊓ π.ker ≤ ρ.twistedCentralizer π :=
  twistedCentralizer_inf_ker (ρ := ρ).ge.trans inf_le_left

/-- The values of a section of `π` extending `ρ` lie in the twisted centralizer of `ρ`. -/
theorem apply_mem_twistedCentralizer {φ : W →* L} (hφ : π.comp φ = MonoidHom.id W)
    (hρ : φ.comp P.subtype = ρ) (w : W) : φ w ∈ ρ.twistedCentralizer π := by
  have hw : π (φ w) = w := DFunLike.congr_fun hφ w
  intro p
  rw [← hρ, hw]
  simp [MulAut.conjNormal_apply]

/-- If `ρ` extends to a section of `π`, the twisted centralizer of `ρ` projects onto `W`. -/
theorem map_twistedCentralizer_eq_top {φ : W →* L} (hφ : π.comp φ = MonoidHom.id W)
    (hρ : φ.comp P.subtype = ρ) : (ρ.twistedCentralizer π).map π = ⊤ :=
  eq_top_iff.mpr fun w _ ↦
    ⟨φ w, apply_mem_twistedCentralizer hφ hρ w, DFunLike.congr_fun hφ w⟩

/-- In a semidirect product `H ⋊[α] W`, the twisted centralizer of `inr ∘ P.subtype` consists of
the elements whose first coordinate is fixed by every element of `P`. -/
theorem mem_twistedCentralizer_inr_comp_subtype_iff {H : Type*} [Group H] {α : W →* MulAut H}
    {x : H ⋊[α] W} :
    x ∈ ((SemidirectProduct.inr : W →* H ⋊[α] W).comp P.subtype).twistedCentralizer rightHom ↔
      ∀ p ∈ P, α p x.left = x.left := by
  have key (p : P) : x * SemidirectProduct.inr (p : W) * x⁻¹ =
      SemidirectProduct.inl (x.left * α (x.right * p * x.right⁻¹) x.left⁻¹) *
        SemidirectProduct.inr (x.right * p * x.right⁻¹) := by
    ext <;> simp [mul_assoc]
  simp only [mem_twistedCentralizer, coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    rightHom_eq_right, key, MulAut.conjNormal_apply, mul_eq_right,
    map_eq_one_iff _ SemidirectProduct.inl_injective, mul_inv_eq_one, map_inv]
  refine ⟨fun h q hq ↦ ?_, fun h p ↦ (h _ (‹P.Normal›.conj_mem _ p.property _)).symm⟩
  have hq' : x.right⁻¹ * q * x.right ∈ P := by simpa using ‹P.Normal›.conj_mem _ hq x.right⁻¹
  simpa [mul_assoc] using (h ⟨_, hq'⟩).symm

/-- If `P` acts trivially on `H`, the twisted centralizer of `inr ∘ P.subtype` is all of
`H ⋊[α] W`. -/
theorem twistedCentralizer_inr_comp_subtype_eq_top {H : Type*} [Group H] {α : W →* MulAut H}
    (hα : P ≤ α.ker) :
    ((SemidirectProduct.inr : W →* H ⋊[α] W).comp P.subtype).twistedCentralizer rightHom = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_twistedCentralizer_inr_comp_subtype_iff.mpr fun _ hp ↦ by
    rw [mem_ker.mp (hα hp), MulAut.one_apply]

end MonoidHom

namespace TauCeti.WildInertialParameter

open MonoidHom

variable {L W : Type*} [Group L] [Group W] {P : Subgroup W} [P.Normal] {π : L →* W}
  (ρ : WildInertialParameter π P.subtype)

/-- The twisted centralizer of a wild inertial parameter projects onto `W`. -/
theorem map_twistedCentralizer_eq_top : (ρ.toMonoidHom.twistedCentralizer π).map π = ⊤ := by
  obtain ⟨φ, hφ, hρ⟩ := ρ.exists_section
  exact MonoidHom.map_twistedCentralizer_eq_top hφ hρ

/-- The twisted centralizer of a wild inertial parameter `ρ` as an extension of `W` by the
centralizer of the image of `ρ` in the kernel of `π`. -/
def twistedCentralizerExtension :
    GroupExtension ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)
      ↥(ρ.toMonoidHom.twistedCentralizer π) W where
  inl := Subgroup.inclusion centralizer_inf_ker_le_twistedCentralizer
  rightHom := π.domRestrict _
  inl_injective := Subgroup.inclusion_injective _
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [mem_range, mem_ker, domRestrict_apply]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨c, rfl⟩
      exact c.property.2
    · have hc : (x : L) ∈ Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker := by
        rw [← twistedCentralizer_inf_ker]
        exact ⟨x.property, hx⟩
      exact ⟨⟨x, hc⟩, rfl⟩
  rightHom_surjective w := by
    obtain ⟨φ, hφ, hρ⟩ := ρ.exists_section
    exact ⟨⟨φ w, apply_mem_twistedCentralizer hφ hρ w⟩, DFunLike.congr_fun hφ w⟩

@[simp]
theorem coe_twistedCentralizerExtension_inl_apply
    (c : ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)) :
    (ρ.twistedCentralizerExtension.inl c : L) = c :=
  (rfl)

@[simp]
theorem twistedCentralizerExtension_rightHom_apply (x : ρ.toMonoidHom.twistedCentralizer π) :
    ρ.twistedCentralizerExtension.rightHom x = π x :=
  (rfl)

/-- The conjugation action in the twisted centralizer extension is conjugation in `L`. -/
@[simp]
theorem coe_twistedCentralizerExtension_conjAct_apply (x : ρ.toMonoidHom.twistedCentralizer π)
    (c : ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)) :
    (ρ.twistedCentralizerExtension.conjAct x c : L) = x * c * (x : L)⁻¹ := by
  simpa using
    congrArg Subtype.val (ρ.twistedCentralizerExtension.inl_conjAct_comm (e := x) (n := c))

variable {φ : W →* L} (hφ : π.comp φ = MonoidHom.id W) (hρ : φ.comp P.subtype = ρ.toMonoidHom)

/-- A section `φ` of `π` extending the wild inertial parameter `ρ` splits the twisted centralizer
extension. -/
def twistedCentralizerSplitting : ρ.twistedCentralizerExtension.Splitting where
  toMonoidHom := φ.codRestrict _ (apply_mem_twistedCentralizer hφ hρ)
  rightInverse_rightHom w := DFunLike.congr_fun hφ w

@[simp]
theorem coe_twistedCentralizerSplitting_apply (w : W) :
    (ρ.twistedCentralizerSplitting hφ hρ w : L) = φ w :=
  (rfl)

/-- The action of `W` on the centralizer of `ρ` defined by the splitting `φ` is conjugation by
`φ w`. -/
theorem coe_twistedCentralizerSplitting_conjAct_apply (w : W)
    (c : ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)) :
    ((ρ.twistedCentralizerSplitting hφ hρ).conjAct w c : L) = φ w * c * (φ w)⁻¹ :=
  congrArg Subtype.val ((ρ.twistedCentralizerSplitting hφ hρ).inl_conjAct w c)

/-- The twisted centralizer of a wild inertial parameter `ρ` is the semidirect product of the
centralizer of `ρ` in the kernel of `π` by `W`, acting through conjugation by a section `φ`
extending `ρ`: `(c, w) ↦ c * φ w`. -/
noncomputable def twistedCentralizerMulEquiv :
    SemidirectProduct ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker) W
      (ρ.twistedCentralizerSplitting hφ hρ).conjAct ≃* ρ.toMonoidHom.twistedCentralizer π :=
  (ρ.twistedCentralizerSplitting hφ hρ).semidirectProductMulEquiv

/- The following specialize `GroupExtension.Splitting.semidirectProductMulEquiv_apply`,
`GroupExtension.Splitting.semidirectProductMulEquiv_symm_right` and
`GroupExtension.Splitting.inl_semidirectProductMulEquiv_symm_left` to the twisted centralizer. -/
@[simp]
theorem coe_twistedCentralizerMulEquiv_apply
    (x : SemidirectProduct ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker) W
      (ρ.twistedCentralizerSplitting hφ hρ).conjAct) :
    (ρ.twistedCentralizerMulEquiv hφ hρ x : L) = x.left * φ x.right :=
  congrArg Subtype.val ((ρ.twistedCentralizerSplitting hφ hρ).semidirectProductMulEquiv_apply x)

@[simp]
theorem twistedCentralizerMulEquiv_symm_apply_right (x : ρ.toMonoidHom.twistedCentralizer π) :
    ((ρ.twistedCentralizerMulEquiv hφ hρ).symm x).right = π x :=
  (ρ.twistedCentralizerSplitting hφ hρ).semidirectProductMulEquiv_symm_right x

@[simp]
theorem coe_twistedCentralizerMulEquiv_symm_apply_left (x : ρ.toMonoidHom.twistedCentralizer π) :
    (((ρ.twistedCentralizerMulEquiv hφ hρ).symm x).left : L) = x * (φ (π x))⁻¹ :=
  congrArg Subtype.val
    ((ρ.twistedCentralizerSplitting hφ hρ).inl_semidirectProductMulEquiv_symm_left x)

include hφ hρ in
/-- If `W` has trivial centre, the centre of the twisted centralizer is the part of the centre
of `C(ρ)` fixed by conjugation by an extension `φ`. Both subgroups are viewed in `L`, so the
identification preserves each element of the invariant dual centre. -/
theorem map_center_twistedCentralizer (hW : Subgroup.center W = ⊥) :
    (Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)).map
        (ρ.toMonoidHom.twistedCentralizer π).subtype =
      (Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
        (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
          Subgroup.centralizer (Set.range φ) := by
  let E := ρ.twistedCentralizerExtension
  let s := ρ.twistedCentralizerSplitting hφ hρ
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hk := E.rightHom.center_le_ker E.rightHom_surjective hW hx
    rw [← E.range_inl_eq_ker_rightHom] at hk
    obtain ⟨c, rfl⟩ := hk
    refine ⟨⟨c, Subgroup.mem_center_iff.mpr fun d ↦ E.inl_injective ?_, ?_⟩,
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    · rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hx (E.inl d)]
    · exact (ρ.coe_twistedCentralizerExtension_inl_apply c).symm
    · rintro _ ⟨w, rfl⟩
      have h := congrArg Subtype.val (Subgroup.mem_center_iff.mp hx (s w))
      simpa only [s, Subgroup.coe_mul, Subgroup.subtype_apply,
        coe_twistedCentralizerSplitting_apply] using h
  · rintro ⟨⟨c, hc, rfl⟩, hφc⟩
    refine ⟨E.inl c, Subgroup.mem_center_iff.mpr fun x ↦ ?_,
      ρ.coe_twistedCentralizerExtension_inl_apply c⟩
    obtain ⟨y, rfl⟩ := (ρ.twistedCentralizerMulEquiv hφ hρ).surjective x
    apply Subtype.ext
    have hd := congrArg Subtype.val (Subgroup.mem_center_iff.mp hc y.left)
    have hw := Subgroup.mem_centralizer_iff.mp hφc _ ⟨y.right, rfl⟩
    simp only [E, Subgroup.coe_mul, coe_twistedCentralizerMulEquiv_apply,
      coe_twistedCentralizerExtension_inl_apply, Subgroup.subtype_apply] at hd hw ⊢
    rw [mul_assoc, hw, ← mul_assoc, hd, mul_assoc]

end TauCeti.WildInertialParameter
