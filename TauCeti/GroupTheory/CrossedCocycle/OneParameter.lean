/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# Multiplication of a crossed cocycle by a one-parameter subgroup

Let `c` be a crossed cocycle for an action `α` of `Γ` on `H`. Let `Γ` act on a commutative group `A`
by `χ`, let `u : A → H` be a homomorphism with `c γ * α γ (u a) * (c γ)⁻¹ = u (χ γ a)`, and let `τ`
be a crossed cocycle for `χ`. Then `γ ↦ u (τ γ) * c γ` is a crossed cocycle for `α`, with the same
property. The operation with `τ⁻¹` is the inverse operation.

In the theory of Langlands parameters, `Γ` is the Weil group, `A` is the additive group of the
coefficients, `χ` is the character `w ↦ q ^ (-deg w)`, `u a = exp (a N)` for the monodromy `N`, and
`τ` extends the `ℓ`-adic tame character. The operation with `τ⁻¹` removes the monodromy from a
parameter `φ`: it gives `φ₀ w = exp (-τ w N) * φ w`, which is trivial exactly where
`φ w = exp (τ w N)`. The extension `τ` depends on a Frobenius element, that is, on a section of the
projection of `Γ` to the unramified quotient (`TauCeti.CrossedCocycle.ofKer`).

## Main definitions

* `TauCeti.CrossedCocycle.mulMap`: the crossed cocycle `γ ↦ u (τ γ) * c γ`.
* `TauCeti.CrossedCocycle.ofKer`: the extension of an equivariant homomorphism from the kernel of a
  split surjection to a crossed cocycle.

## Main results

* `TauCeti.CrossedCocycle.mulMap_inv_mulMap`: the operations with `τ` and `τ⁻¹` are inverse.
* `TauCeti.CrossedCocycle.mulMap_inv_apply_eq_one_iff`: the result is trivial exactly where `c`
  agrees with `u ∘ τ`.
* `TauCeti.CrossedCocycle.smul_mulMap`: compatibility with gauge.
* `TauCeti.CrossedCocycle.eq_ofKer`: uniqueness of the extension.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5 and the construction before it](https://arxiv.org/abs/2102.13459)
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}

/-! ### Multiplication by the values of a one-parameter subgroup -/

section MulMap

variable {A : Type*} [CommGroup A] {χ : Γ →* MulAut A}

/-- The crossed cocycle `γ ↦ u (τ γ) * c γ`, for a crossed cocycle `τ` with values in a commutative
group `A` and a homomorphism `u : A → H` that is equivariant for the action twisted by `c`. -/
def mulMap (c : CrossedCocycle α) (u : A →* H) (hu : ∀ γ a, u (χ γ a) = c.twistAction γ (u a))
    (τ : CrossedCocycle χ) : CrossedCocycle α where
  toFun γ := u (τ γ) * c γ
  map_mul' γ δ := by simp [τ.apply_mul, c.apply_mul, hu, mul_assoc]

variable (c : CrossedCocycle α) (u : A →* H) (hu : ∀ γ a, u (χ γ a) = c.twistAction γ (u a))
  (τ τ' : CrossedCocycle χ)

@[simp]
theorem mulMap_apply (γ : Γ) : c.mulMap u hu τ γ = u (τ γ) * c γ :=
  (rfl)

@[simp]
theorem mulMap_one : c.mulMap u hu 1 = c :=
  ext fun γ ↦ by simp

/-- The homomorphism `u` is also equivariant for the action twisted by `γ ↦ u (τ γ) * c γ`, because
`A` is commutative. -/
theorem map_eq_twistAction_mulMap (γ : Γ) (a : A) :
    u (χ γ a) = (c.mulMap u hu τ).twistAction γ (u a) := by
  have h : u (τ γ) * u (χ γ a) * (u (τ γ))⁻¹ = u (χ γ a) := by
    rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  rw [twistAction_apply, mulMap_apply, mul_inv_rev, ← h, hu, twistAction_apply]
  simp [mul_assoc]

/-- Multiplication by `u ∘ τ` and then by `u ∘ τ'` is multiplication by `u ∘ τ''`, where `τ''` is
the product of `τ'` and `τ`. -/
theorem mulMap_mulMap (τ'' : CrossedCocycle χ) (h : ∀ γ, τ'' γ = τ' γ * τ γ) :
    (c.mulMap u hu τ).mulMap u (c.map_eq_twistAction_mulMap u hu τ) τ' = c.mulMap u hu τ'' :=
  ext fun γ ↦ by simp [h, mul_assoc]

/-- The inverse of a crossed cocycle with values in a commutative group. -/
instance instInv : Inv (CrossedCocycle χ) where
  inv τ := τ.map invMonoidHom fun γ a ↦ by simp

@[simp]
theorem inv_apply (γ : Γ) : τ⁻¹ γ = (τ γ)⁻¹ :=
  τ.map_apply invMonoidHom _ γ

/-- Multiplication by `u ∘ τ⁻¹` is inverse to multiplication by `u ∘ τ`. -/
@[simp]
theorem mulMap_inv_mulMap :
    (c.mulMap u hu τ).mulMap u (c.map_eq_twistAction_mulMap u hu τ) τ⁻¹ = c := by
  rw [mulMap_mulMap (τ'' := 1) (h := fun γ ↦ by simp), mulMap_one]

/-- The crossed cocycle `γ ↦ u (τ γ)⁻¹ * c γ` is trivial exactly where `c` agrees with `u ∘ τ`. -/
theorem mulMap_inv_apply_eq_one_iff (γ : Γ) : c.mulMap u hu τ⁻¹ γ = 1 ↔ c γ = u (τ γ) := by
  rw [mulMap_apply, inv_apply, map_inv, inv_mul_eq_one, eq_comm]

/-- Gauge by `h` replaces `u` by its conjugate by `h`. -/
theorem smul_mulMap (h : H) :
    h • c.mulMap u hu τ = (h • c).mulMap ((MulAut.conj h).toMonoidHom.comp u)
      (fun γ a ↦ by simp [hu, mul_assoc]) τ :=
  ext fun γ ↦ by simp [mul_assoc]

end MulMap

/-! ### Extension from the kernel of a split surjection -/

section OfKer

variable {Γ G A : Type*} [Group Γ] [Group G] [CommGroup A] {χ : G →* MulAut A} {p : Γ →* G}
  {s : G →* Γ}

private theorem mul_section_mem_ker (hs : p.comp s = MonoidHom.id G) (γ : Γ) :
    γ * (s (p γ))⁻¹ ∈ p.ker := by
  have h : p (s (p γ)) = p γ := DFunLike.congr_fun hs (p γ)
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

/-- Let `s` be a section of a homomorphism `p : Γ → G`, and let `t` be a homomorphism from the
kernel of `p` to a `G`-module `A` that is equivariant for conjugation. This is the crossed cocycle
`γ ↦ t (γ * (s (p γ))⁻¹)`, which agrees with `t` on the kernel and is trivial on the section. -/
def ofKer (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ γ (n : p.ker), t ⟨γ * n * γ⁻¹, p.normal_ker.conj_mem _ n.property γ⟩ = χ (p γ) (t n)) :
    CrossedCocycle (χ.comp p) where
  toFun γ := t ⟨γ * (s (p γ))⁻¹, by exact mul_section_mem_ker hs γ⟩
  map_mul' γ δ := by
    rw [mul_comm, MonoidHom.comp_apply, ← ht, ← map_mul]
    congr 1
    ext
    simp [mul_assoc]

theorem ofKer_apply_of_mem (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ γ (n : p.ker), t ⟨γ * n * γ⁻¹, p.normal_ker.conj_mem _ n.property γ⟩ = χ (p γ) (t n))
    (n : p.ker) : ofKer hs t ht n = t n := by
  have hn : p n = 1 := n.property
  simp [ofKer, hn]

theorem ofKer_apply_section (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ γ (n : p.ker), t ⟨γ * n * γ⁻¹, p.normal_ker.conj_mem _ n.property γ⟩ = χ (p γ) (t n))
    (g : G) : ofKer hs t ht (s g) = 1 := by
  have hg : p (s g) = g := DFunLike.congr_fun hs g
  refine (congrArg t (Subtype.ext ?_)).trans (_root_.map_one t)
  simp [hg]

/-- A crossed cocycle that is trivial on the section is determined by its restriction to the
kernel. -/
theorem eq_ofKer (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ γ (n : p.ker), t ⟨γ * n * γ⁻¹, p.normal_ker.conj_mem _ n.property γ⟩ = χ (p γ) (t n))
    (τ : CrossedCocycle (χ.comp p)) (hτ : ∀ n : p.ker, τ n = t n) (hτs : ∀ g, τ (s g) = 1) :
    τ = ofKer hs t ht := by
  ext γ
  have h := τ.apply_mul (γ * (s (p γ))⁻¹) (s (p γ))
  rw [inv_mul_cancel_right, hτs, _root_.map_one, mul_one] at h
  exact h.trans (hτ ⟨_, mul_section_mem_ker hs γ⟩)

end OfKer

end TauCeti.CrossedCocycle
