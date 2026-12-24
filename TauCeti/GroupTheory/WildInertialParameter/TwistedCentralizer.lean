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

Like those of `φ`, the values of a homomorphism `ψ : W × S →* L` over `W` extending `ρ`, such as a
Langlands parameter of `W × SL₂(ℂ)`, lie in the twisted centralizer.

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
* `MonoidHom.range_le_twistedCentralizer_of_prod`: the values of a homomorphism on `W × S` over `W`
  extending `ρ` lie in the twisted centralizer.
* `MonoidHom.twistedCentralizer_conj_comp`: conjugating `ρ` by an element of the kernel of `π`
  conjugates its twisted centralizer.
* `MonoidHom.mem_twistedCentralizer_inr_comp_subtype_iff`: the twisted centralizer of
  `inr ∘ P.subtype` in `H ⋊[α] W`.
* `TauCeti.WildInertialParameter.smul_eq_self_iff_mem_twistedCentralizer`: the stabilizer of `ρ`
  for conjugation by the kernel of `π` consists of the elements of the twisted centralizer.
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

/-- Let `ψ : D →* L` be a homomorphism over `δ : D →* W` which restricts to `ρ` along a
homomorphism `j : P →* D`. If conjugation by `d : D` acts on `j` as conjugation by `δ d` on `P`,
then the values of `ψ` lie in the twisted centralizer of `ρ`. -/
theorem apply_mem_twistedCentralizer_of_comp {D : Type*} [Group D] {ψ : D →* L} {δ : D →* W}
    {j : P →* D} (hψ : π.comp ψ = δ) (hρ : ψ.comp j = ρ)
    (hj : ∀ d p, d * j p * d⁻¹ = j (MulAut.conjNormal (δ d) p)) (d : D) :
    ψ d ∈ ρ.twistedCentralizer π := by
  have hd : π (ψ d) = δ d := DFunLike.congr_fun hψ d
  refine mem_twistedCentralizer.mpr fun p ↦ ?_
  rw [← hρ, hd, comp_apply, comp_apply, ← hj, map_mul, map_mul, map_inv]

/-- The values of a section of `π` extending `ρ` lie in the twisted centralizer of `ρ`. -/
theorem apply_mem_twistedCentralizer {φ : W →* L} (hφ : π.comp φ = MonoidHom.id W)
    (hρ : φ.comp P.subtype = ρ) (w : W) : φ w ∈ ρ.twistedCentralizer π :=
  apply_mem_twistedCentralizer_of_comp hφ hρ (fun _ _ ↦ (MulAut.conjNormal_apply _ _).symm) w

/-- Let `ψ : W × S →* L` be a homomorphism over the first projection, such as a Langlands
parameter of `W × SL₂(ℂ)`. If `ψ` restricts to `ρ` on `P`, its values lie in the twisted
centralizer of `ρ`. -/
theorem range_le_twistedCentralizer_of_prod {S : Type*} [Group S] {ψ : W × S →* L}
    (hψ : π.comp ψ = MonoidHom.fst W S)
    (hρ : ψ.comp ((MonoidHom.inl W S).comp P.subtype) = ρ) :
    ψ.range ≤ ρ.twistedCentralizer π := by
  rintro _ ⟨d, rfl⟩
  exact apply_mem_twistedCentralizer_of_comp hψ hρ
    (fun d p ↦ Prod.ext (MulAut.conjNormal_apply _ _).symm (by simp)) d

/-- Conjugating `ρ` by an element `x` of the kernel of `π` conjugates its twisted centralizer
by `x`. -/
theorem twistedCentralizer_conj_comp (hx : x ∈ π.ker) :
    ((MulAut.conj x).toMonoidHom.comp ρ).twistedCentralizer π =
      (ρ.twistedCentralizer π).map (MulAut.conj x).toMonoidHom := by
  ext y
  rw [Subgroup.mem_map_equiv, mem_twistedCentralizer, mem_twistedCentralizer]
  have hy : π ((MulAut.conj x).symm y) = π y := by simp [mem_ker.mp hx]
  refine forall_congr' fun p ↦ ?_
  rw [hy, ← (MulAut.conj x).injective.eq_iff (b := ρ (MulAut.conjNormal (π y) p))]
  simp [mul_assoc]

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

/-- If `W` has trivial centre, the centre of the twisted centralizer of `ρ` lies in the kernel of
`π`. -/
theorem apply_eq_one_of_mem_center (hW : Subgroup.center W = ⊥)
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    π (z : ρ.toMonoidHom.twistedCentralizer π) = 1 := by
  rw [← ρ.twistedCentralizerExtension_rightHom_apply]
  exact ρ.twistedCentralizerExtension.rightHom.center_le_ker
    ρ.twistedCentralizerExtension.rightHom_surjective hW z.property

/-- The central elements of `L` in the kernel of `π` lie in the twisted centralizer of `ρ`. -/
theorem center_inf_ker_le_twistedCentralizer :
    Subgroup.center L ⊓ π.ker ≤ ρ.toMonoidHom.twistedCentralizer π :=
  (inf_le_inf_right _ (Subgroup.center_le_centralizer _)).trans
    MonoidHom.centralizer_inf_ker_le_twistedCentralizer

section Conj

variable {ρ} {ρ' : WildInertialParameter π P.subtype}

/-- If `x • ρ = ρ'`, conjugation by `x` maps the twisted centralizer of `ρ` onto that of `ρ'`. -/
theorem map_conj_twistedCentralizer {x : π.ker} (h : x • ρ = ρ') :
    (ρ.toMonoidHom.twistedCentralizer π).map (MulAut.conj (x : L)).toMonoidHom =
      ρ'.toMonoidHom.twistedCentralizer π := by
  rw [← h, toMonoidHom_smul, MonoidHom.twistedCentralizer_conj_comp x.property]

/-- An element `x` of the kernel of `π` satisfies `x • ρ = ρ` exactly when it lies in the twisted
centralizer of `ρ`. -/
theorem smul_eq_self_iff_mem_twistedCentralizer {x : π.ker} :
    x • ρ = ρ ↔ (x : L) ∈ ρ.toMonoidHom.twistedCentralizer π := by
  simp [MonoidHom.mem_twistedCentralizer, MonoidHom.mem_ker.mp x.property,
    WildInertialParameter.ext_iff]

/-- If the values of `ψ` lie in the twisted centralizer of `ρ`, then the values of the conjugate of
`ψ` by `x` lie in the twisted centralizer of `x • ρ`. -/
theorem range_le_twistedCentralizer_of_conj {D : Type*} [Group D] {ψ ψ' : D →* L} {x : π.ker}
    (h : x • ρ = ρ') (hc : (MulAut.conj (x : L)).toMonoidHom.comp ψ = ψ')
    (hψ : ψ.range ≤ ρ.toMonoidHom.twistedCentralizer π) :
    ψ'.range ≤ ρ'.toMonoidHom.twistedCentralizer π := by
  rw [← hc, MonoidHom.range_comp, ← map_conj_twistedCentralizer h]
  exact Subgroup.map_mono hψ

end Conj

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
of `C(ρ)` fixed by conjugation by an extension `φ`. Both sides are subgroups of `L`, given
as images under the subgroup inclusions. -/
theorem map_center_twistedCentralizer (hW : Subgroup.center W = ⊥) :
    (Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)).map
        (ρ.toMonoidHom.twistedCentralizer π).subtype =
      (Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
        (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
          Subgroup.centralizer (Set.range φ) := by
  let s := ρ.twistedCentralizerSplitting hφ hρ
  rw [s.center_eq hW]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨c, hc, rfl⟩, hs⟩, rfl⟩
    refine ⟨⟨c, hc, (ρ.coe_twistedCentralizerExtension_inl_apply c).symm⟩,
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨w, rfl⟩
    have h := congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hs _ ⟨w, rfl⟩)
    simpa only [s, Subgroup.coe_mul, Subgroup.subtype_apply,
      coe_twistedCentralizerSplitting_apply] using h
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    refine ⟨ρ.twistedCentralizerExtension.inl c, ⟨⟨c, hc, rfl⟩,
      Subgroup.mem_centralizer_iff.mpr ?_⟩, ρ.coe_twistedCentralizerExtension_inl_apply c⟩
    rintro _ ⟨w, rfl⟩
    apply Subtype.ext
    simpa only [s, Subgroup.coe_mul, Subgroup.subtype_apply,
      coe_twistedCentralizerSplitting_apply, coe_twistedCentralizerExtension_inl_apply] using
      Subgroup.mem_centralizer_iff.mp h _ ⟨w, rfl⟩

end TauCeti.WildInertialParameter
