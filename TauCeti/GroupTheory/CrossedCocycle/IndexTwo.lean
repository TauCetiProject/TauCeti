/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Int.Order.Units
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import Mathlib.Tactic.Group
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Crossed cocycles for an action through a quadratic character

Let `β : Q →* MulAut H` be an action and `η : Γ →* Q` a homomorphism, and let `Γ` act on `H` through
`η`. A crossed cocycle `c` of `Γ` restricts to a homomorphism `TauCeti.CrossedCocycle.kerHom` from
the kernel `N` of `η` to `H`.

For `Q = {±1}` the restriction to `N` and the value at one element `s` with `η s = -1` determine
`c`. A homomorphism `r : N →* H` and an element `h : H` come from a crossed cocycle exactly when

* `r(s n s⁻¹) h = h θ(r(n))` for all `n ∈ N`, and
* `r(s²) = h θ(h)`,

where `θ` is the action of `-1`. For example, the parameters of a unitary group over a local field
`F`, split by a quadratic extension `E`, are crossed cocycles of the Weil group of `F` for an action
through the character of `E`, and this describes them by their restrictions to the Weil group of
`E`.

## Main definitions

* `TauCeti.CrossedCocycle.ofKerHom`: the crossed cocycle with given restriction to the kernel of a
  homomorphism to `{±1}` and given value at `s`.

## Main results

* `TauCeti.CrossedCocycle.ext_of_kerHom_eq`: the restriction and the value at `s` determine the
  crossed cocycle.
* `TauCeti.CrossedCocycle.continuous_kerHom_iff`: if the kernel is open, a crossed cocycle is
  continuous exactly when its restriction to the kernel is.
-/

public section

namespace TauCeti.CrossedCocycle

section Continuity

variable {Γ Q H : Type*} [Group Γ] [Group Q] [Group H] {β : Q →* MulAut H} {η : Γ →* Q}

/-- If the kernel of `η` is open, a crossed cocycle is continuous exactly when its restriction to
the kernel is continuous. -/
theorem continuous_kerHom_iff [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [TopologicalSpace H]
    [SeparatelyContinuousMul H] (hη : IsOpen (η.ker : Set Γ))
    {c : CrossedCocycle (β.comp η)} : Continuous c.kerHom ↔ Continuous c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦
    (hc.comp continuous_subtypeVal).congr fun n ↦ (c.kerHom_apply n).symm⟩
  rw [η.ker.continuous_iff_forall_continuous_mul_of_isOpen hη]
  intro x
  refine (hc.mul_const (c x)).congr fun n ↦ ?_
  simp [c.apply_mul, MonoidHom.mem_ker.mp n.property]

end Continuity

section Quadratic

variable {Γ H : Type*} [Group Γ] [Group H] {β : ℤˣ →* MulAut H} {χ : Γ →* ℤˣ} {s : Γ}

private theorem mul_inv_mem_ker (hs : χ s = -1) {γ : Γ} (hγ : χ γ ≠ 1) : γ * s⁻¹ ∈ χ.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, hs, Int.units_ne_iff_eq_neg.mp hγ, mul_inv_cancel]

/-- The restriction to the kernel of `χ` and the value at an element `s` with `χ s = -1` determine
a crossed cocycle. -/
theorem ext_of_kerHom_eq (hs : χ s = -1) {c c' : CrossedCocycle (β.comp χ)}
    (hker : c.kerHom = c'.kerHom) (h : c s = c' s) : c = c' := by
  have hker' {n : Γ} (hn : n ∈ χ.ker) : c n = c' n := by
    simpa using DFunLike.congr_fun hker ⟨n, hn⟩
  ext γ
  by_cases hγ : χ γ = 1
  · exact hker' hγ
  · rw [← inv_mul_cancel_right γ s, c.apply_mul, c'.apply_mul, hker' (mul_inv_mem_ker hs hγ), h]

/-- The restriction `r` to the kernel and the value `h` at `s` satisfy
`r(s n s⁻¹) h = h θ(r(n))`, where `θ` is the action of `-1`. -/
theorem kerHom_conjNormal_mul (hs : χ s = -1) (c : CrossedCocycle (β.comp χ)) (n : χ.ker) :
    c.kerHom (MulAut.conjNormal s n) * c s = c s * β (-1) (c.kerHom n) := by
  have h₁ := c.apply_mul (MulAut.conjNormal s n : χ.ker) s
  have h₂ := c.apply_mul s n
  rw [MulAut.conjNormal_apply, inv_mul_cancel_right, h₂] at h₁
  have hn : χ n = 1 := n.property
  simpa [hs, hn] using h₁.symm

/-- The value at the square of an element `s` with `χ s = -1`. -/
theorem apply_mul_self (hs : χ s = -1) (c : CrossedCocycle (β.comp χ)) :
    c (s * s) = c s * β (-1) (c s) := by
  simp [c.apply_mul, hs]

section OfKerHom

/-- The extension of a homomorphism on the kernel of `χ` by `1`. It avoids proofs of membership in
the kernel in the construction of `ofKerHom`. -/
private def extendKer (r : χ.ker →* H) (n : Γ) : H :=
  if hn : χ n = 1 then r ⟨n, hn⟩ else 1

private theorem extendKer_coe (r : χ.ker →* H) (n : χ.ker) : extendKer r n = r n :=
  dite_eq_left (MonoidHom.mem_ker.mp n.property)

private theorem extendKer_mul (r : χ.ker →* H) {m n : Γ} (hm : χ m = 1) (hn : χ n = 1) :
    extendKer r (m * n) = extendKer r m * extendKer r n := by
  simpa only [← extendKer_coe, Subgroup.coe_mul] using map_mul r ⟨m, hm⟩ ⟨n, hn⟩

private theorem neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

variable (hs : χ s = -1) (r : χ.ker →* H) (h : H)
  (hconj : ∀ n, r (MulAut.conjNormal s n) * h = h * β (-1) (r n))
  (hsq : ∀ n : χ.ker, (n : Γ) = s * s → r n = h * β (-1) h)

/-- The crossed cocycle whose restriction to the kernel of `χ` is `r` and whose value at `s`
is `h`. -/
def ofKerHom : CrossedCocycle (β.comp χ) where
  toFun γ := if χ γ = 1 then extendKer r γ else extendKer r (γ * s⁻¹) * h
  map_mul' γ δ := by
    have hr_conj {n : Γ} (hn : χ n = 1) :
        extendKer r (s * n * s⁻¹) * h = h * β (-1) (extendKer r n) := by
      simpa only [← extendKer_coe, MulAut.conjNormal_apply] using hconj ⟨n, hn⟩
    have hr_sq : extendKer r (s * s) = h * β (-1) h := by
      simpa only [← extendKer_coe] using hsq ⟨s * s, by simp [hs]⟩ rfl
    rcases Int.units_eq_one_or (χ γ) with hγ | hγ <;> rcases Int.units_eq_one_or (χ δ) with hδ | hδ
    · simp [hγ, hδ, extendKer_mul]
    · have hδ' : χ (δ * s⁻¹) = 1 := by simp [hs, hδ]
      simp [hγ, hδ, neg_one_ne_one, mul_assoc γ, extendKer_mul r hγ hδ', mul_assoc (extendKer r γ)]
    · have hγ' : χ (γ * s⁻¹) = 1 := by simp [hs, hγ]
      have hδ' : χ (s * δ * s⁻¹) = 1 := by simp [hδ]
      have hγδ : γ * δ * s⁻¹ = γ * s⁻¹ * (s * δ * s⁻¹) := by group
      simp only [map_mul, hγ, hδ, neg_one_ne_one, MonoidHom.comp_apply, mul_one, ↓reduceIte]
      rw [hγδ, extendKer_mul r hγ' hδ', mul_assoc, hr_conj hδ, mul_assoc]
    · have hγ' : χ (γ * s⁻¹) = 1 := by simp [hs, hγ]
      have hδ' : χ (δ * s⁻¹) = 1 := by simp [hs, hδ]
      have hδs : χ (s * (δ * s⁻¹) * s⁻¹) = 1 := by simp [hs, hδ]
      have hss : χ (s * s) = 1 := by simp [hs]
      have hγδ : γ * δ = γ * s⁻¹ * (s * (δ * s⁻¹) * s⁻¹ * (s * s)) := by group
      simp only [map_mul, hγ, hδ, neg_one_ne_one, MonoidHom.comp_apply, neg_mul_neg, mul_one,
        ↓reduceIte]
      rw [hγδ, extendKer_mul r hγ' (by rw [map_mul, hδs, hss, one_mul]), extendKer_mul r hδs hss,
        hr_sq, ← mul_assoc (extendKer r (s * _ * _)), hr_conj hδ']
      simp only [mul_assoc]

@[simp]
theorem kerHom_ofKerHom : (ofKerHom hs r h hconj hsq).kerHom = r := by
  ext n
  rw [kerHom_apply, ofKerHom, coe_mk, ite_eq_left (MonoidHom.mem_ker.mp n.property), extendKer_coe]

@[simp]
theorem ofKerHom_apply_self : ofKerHom hs r h hconj hsq s = h := by
  have h1 : extendKer r (1 : Γ) = 1 := by simpa using extendKer_coe r 1
  rw [ofKerHom, coe_mk, hs, ite_eq_right neg_one_ne_one, mul_inv_cancel, h1, one_mul]

end OfKerHom

end Quadratic

end TauCeti.CrossedCocycle
