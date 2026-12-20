/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Crossed cocycles of a finite group and uniquely divisible kernels

Let `Γ` be a finite group that acts on the groups `H` and `H'`, and let `f : H → H'` be an
equivariant homomorphism. Assume that the kernel of `f` is commutative and that the power map
`x ↦ x ^ |Γ|` is bijective on it. This file compares the crossed cocycles with values in `H` and in
`H'`.

* Rigidity: two crossed cocycles with values in `H` and the same image in `H'` differ by the gauge
  action of an element of the kernel.
* Lifting: if `f` is surjective, then each crossed cocycle with values in `H'` is the image of a
  crossed cocycle with values in `H`.

So `f` induces a bijection on gauge classes if it is surjective. These are the nonabelian forms of
the vanishing of `H¹` and `H²` of a finite group with coefficients on which the order of the group
is invertible. The proofs take the product over the group and then a root of order `|Γ|`.

For Langlands parameters, `Γ` is a finite quotient of wild inertia, which is a `p`-group, and `f` is
the reduction of the points of the dual group modulo an ideal of square zero in an algebra in which
`p` is invertible. The two results are the reason why wild parameters have no nontrivial
deformations.

## Main results

* `TauCeti.CrossedCocycle.exists_mem_ker_smul_eq_of_map_eq`: rigidity.
* `TauCeti.CrossedCocycle.exists_map_eq_of_bijective_pow`: lifting.
* `TauCeti.CrossedCocycle.exists_smul_eq_iff_exists_smul_map_eq`: two crossed cocycles are gauge
  equivalent exactly when their images are gauge equivalent.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2.
-/

public section

open scoped IsMulCommutative

namespace TauCeti.CrossedCocycle

section Averaging

variable {Γ K : Type*} [Group Γ] [Finite Γ] [CommGroup K]

/-- A crossed homomorphism of a finite group is principal if the power map of the group order is
bijective on the coefficients. The maps `β γ` need not form an action. -/
private theorem exists_mul_inv_eq (hK : Function.Bijective fun x : K ↦ x ^ Nat.card Γ)
    (β : Γ → K →* K) (d : Γ → K) (hd : ∀ γ δ, d (γ * δ) = d γ * β γ (d δ)) :
    ∃ m : K, ∀ γ, m * (β γ m)⁻¹ = d γ := by
  have := Fintype.ofFinite Γ
  obtain ⟨m, hm⟩ := hK.surjective (∏ δ, d δ)
  refine ⟨m, fun γ ↦ hK.injective ?_⟩
  have h : ∏ δ, d δ = d γ ^ Nat.card Γ * β γ (∏ δ, d δ) := by
    refine (Equiv.prod_comp (Equiv.mulLeft γ) d).symm.trans ?_
    simp [hd, Finset.prod_mul_distrib, Nat.card_eq_fintype_card]
  dsimp only at hm ⊢
  rw [mul_pow, inv_pow, ← map_pow, hm, mul_inv_eq_iff_eq_mul]
  exact h

/-- A factor system of a finite group is trivial if the power map of the group order is bijective
on the coefficients. The maps `β γ` need not form an action. -/
private theorem exists_mul_mul_eq (hK : Function.Bijective fun x : K ↦ x ^ Nat.card Γ)
    (β : Γ → K →* K) (F : Γ → Γ → K)
    (hF : ∀ γ δ ε, β γ (F δ ε) * F γ (δ * ε) = F γ δ * F (γ * δ) ε) :
    ∃ t : Γ → K, ∀ γ δ, t γ * β γ (t δ) * F γ δ = t (γ * δ) := by
  have := Fintype.ofFinite Γ
  choose t ht using fun γ ↦ hK.surjective (∏ ε, F γ ε)⁻¹
  refine ⟨t, fun γ δ ↦ hK.injective ?_⟩
  have h : β γ (∏ ε, F δ ε) * ∏ ε, F γ ε = F γ δ ^ Nat.card Γ * ∏ ε, F (γ * δ) ε := by
    rw [← Equiv.prod_comp (Equiv.mulLeft δ) (F γ), map_prod, ← Finset.prod_mul_distrib]
    simp [hF, Finset.prod_mul_distrib, Nat.card_eq_fintype_card]
  dsimp only at ht ⊢
  rw [mul_pow, mul_pow, ← map_pow, ht, ht, ht, map_inv, eq_inv_iff_mul_eq_one, mul_assoc, ← h]
  simp [mul_assoc]

end Averaging

variable {Γ H H' : Type*} [Group Γ] [Group H] [Group H'] {α : Γ →* MulAut H} {α' : Γ →* MulAut H'}
  {f : H →* H'}

/-- The endomorphism `x ↦ h * α γ x * h⁻¹` of the kernel of an equivariant homomorphism. -/
private def kerConj (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (γ : Γ) (h : H) : f.ker →* f.ker where
  toFun x := ⟨h * α γ x * h⁻¹, by simp [MonoidHom.mem_ker, hf, MonoidHom.mem_ker.mp x.property]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

variable [Finite Γ] [IsMulCommutative f.ker]

/-- **Rigidity of crossed cocycles of a finite group.** Assume that the kernel of the equivariant
homomorphism `f` is commutative and that the power map of the order of `Γ` is bijective on it. Then
two crossed cocycles with the same image under `f` differ by the gauge action of an element of the
kernel. -/
theorem exists_mem_ker_smul_eq_of_map_eq (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hK : Function.Bijective fun x : f.ker ↦ x ^ Nat.card Γ) {c c' : CrossedCocycle α}
    (h : c.map f hf = c'.map f hf) : ∃ k ∈ f.ker, k • c = c' := by
  have hc (γ : Γ) : f (c γ) = f (c' γ) := by simpa using congr($h γ)
  obtain ⟨m, hm⟩ := exists_mul_inv_eq hK (fun γ ↦ kerConj hf γ (c γ))
    (fun γ ↦ ⟨c' γ * (c γ)⁻¹, by simp [MonoidHom.mem_ker, hc]⟩)
    fun γ δ ↦ Subtype.ext (by simp [kerConj, apply_mul, mul_assoc])
  refine ⟨m, m.property, ext fun γ ↦ ?_⟩
  have h' : (m : H) * (c γ * α γ m * (c γ)⁻¹)⁻¹ = c' γ * (c γ)⁻¹ := congrArg Subtype.val (hm γ)
  rw [smul_apply, ← mul_left_inj (c γ)⁻¹, ← h']
  simp [mul_assoc]

/-- **Lifting of crossed cocycles of a finite group.** Assume that the equivariant homomorphism `f`
is surjective, that its kernel is commutative and that the power map of the order of `Γ` is
bijective on the kernel. Then each crossed cocycle with values in the target of `f` lifts to a
crossed cocycle with values in the source. -/
theorem exists_map_eq_of_bijective_pow (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hK : Function.Bijective fun x : f.ker ↦ x ^ Nat.card Γ) (hsurj : Function.Surjective f)
    (c : CrossedCocycle α') : ∃ c' : CrossedCocycle α, c'.map f hf = c := by
  choose s hs using fun γ ↦ hsurj (c γ)
  obtain ⟨t, ht⟩ := exists_mul_mul_eq hK (fun γ ↦ kerConj hf γ (s γ))
    (fun γ δ ↦ ⟨s γ * α γ (s δ) * (s (γ * δ))⁻¹, by
      simp [MonoidHom.mem_ker, hf, hs, c.apply_mul]⟩)
    fun γ δ ε ↦ Subtype.ext (by simp [kerConj, mul_assoc])
  refine ⟨{ toFun γ := t γ * s γ, map_mul' γ δ := ?_ }, ext fun γ ↦ ?_⟩
  · rw [← ht γ δ]
    simp [kerConj, mul_assoc]
  · simp [hs, MonoidHom.mem_ker.mp (t γ).property]

/-- Assume that the equivariant homomorphism `f` is surjective, that its kernel is commutative and
that the power map of the order of `Γ` is bijective on the kernel. Then two crossed cocycles are
gauge equivalent exactly when their images under `f` are gauge equivalent. -/
theorem exists_smul_eq_iff_exists_smul_map_eq (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hK : Function.Bijective fun x : f.ker ↦ x ^ Nat.card Γ) (hsurj : Function.Surjective f)
    {c c' : CrossedCocycle α} :
    (∃ h : H, h • c = c') ↔ ∃ h' : H', h' • c.map f hf = c'.map f hf := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨f h, (map_smul f hf h c).symm⟩
  · rintro ⟨h', hh'⟩
    obtain ⟨h, rfl⟩ := hsurj h'
    rw [← map_smul f hf h c] at hh'
    obtain ⟨k, -, hk⟩ := exists_mem_ker_smul_eq_of_map_eq hf hK hh'
    exact ⟨k * h, by rw [mul_smul, hk]⟩

end TauCeti.CrossedCocycle
