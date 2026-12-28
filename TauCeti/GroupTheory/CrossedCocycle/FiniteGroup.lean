/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.CrossedCocycle.Averaging

/-!
# Crossed cocycles of a finite group and uniquely `|Γ|`-divisible kernels

Let `Γ` be a finite group that acts on the groups `H` and `H'`, and let `f : H → H'` be an
equivariant homomorphism. Assume that the kernel of `f` is commutative and that the power map
`x ↦ x ^ |Γ|` is bijective on it. This file compares the crossed cocycles with values in `H` and in
`H'`.

* Rigidity: two crossed cocycles with values in `H` and the same image in `H'` differ by the gauge
  action of an element of the kernel.
* Lifting: if `f` is surjective, then each crossed cocycle with values in `H'` is the image of a
  crossed cocycle with values in `H`.
* Gauge lifting: if `f` is surjective, then each element of `H'` that carries the image of `c` to
  the image of `c'` lifts to an element of `H` that carries `c` to `c'`.

So `f` induces a bijection on gauge classes if it is surjective. These are the nonabelian forms of
the vanishing of `H¹` and `H²` of a finite group with coefficients on which the order of the group
is invertible. The proofs take the product over the group and then a root of order `|Γ|`.

For Langlands parameters, `Γ` is a finite quotient of wild inertia, which is a `p`-group, and `f` is
the reduction of the points of the dual group modulo an ideal of square zero in an algebra in which
`p` is invertible. These results show that square-zero lifts exist and are unique up to gauge by an
element of the reduction kernel.

## Main results

* `TauCeti.CrossedCocycle.exists_mem_ker_smul_eq_of_map_eq`: rigidity.
* `TauCeti.CrossedCocycle.exists_map_eq_of_bijective_pow`: lifting.
* `TauCeti.CrossedCocycle.exists_apply_eq_and_smul_eq_of_bijective_pow`: lifting of gauge
  transformations.
* `TauCeti.CrossedCocycle.exists_smul_eq_iff_exists_smul_map_eq`: if `f` is surjective, then two
  crossed cocycles are gauge equivalent exactly when their images are gauge equivalent.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2.
-/

public section

open scoped IsMulCommutative

namespace TauCeti.CrossedCocycle

variable {Γ H H' : Type*} [Group Γ] [Group H] [Group H'] {α : Γ →* MulAut H} {α' : Γ →* MulAut H'}
  {f : H →* H'}

variable [Finite Γ] [IsMulCommutative f.ker]

/-- **Rigidity of crossed cocycles of a finite group.** Assume that the kernel of the equivariant
homomorphism `f` is commutative and that the power map of the order of `Γ` is bijective on it. Then
two crossed cocycles with the same image under `f` differ by the gauge action of an element of the
kernel. -/
theorem exists_mem_ker_smul_eq_of_map_eq (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hK : Function.Bijective fun x : f.ker ↦ x ^ Nat.card Γ) {c c' : CrossedCocycle α}
    (h : c.map f hf = c'.map f hf) : ∃ k ∈ f.ker, k • c = c' := by
  have hc (γ : Γ) : f (c γ) = f (c' γ) := by simpa using congr($h γ)
  obtain ⟨m, hm⟩ := hK.exists_mul_inv_eq_of_bijective_pow_card
    (fun γ ↦ MonoidHom.kerConj f hf γ (c γ))
    (fun γ ↦ ⟨c' γ * (c γ)⁻¹, by simp [MonoidHom.mem_ker, hc]⟩)
    fun γ δ ↦ Subtype.ext (by simp [MonoidHom.coe_kerConj_apply, apply_mul, mul_assoc])
  refine ⟨m, m.property, ext fun γ ↦ ?_⟩
  have h' : (m : H) * (c γ * α γ m * (c γ)⁻¹)⁻¹ = c' γ * (c γ)⁻¹ := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.coe_kerConj_apply] using
      congrArg Subtype.val (hm γ)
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
  obtain ⟨t, ht⟩ := hK.exists_mul_mul_eq_of_bijective_pow_card
    (fun γ ↦ MonoidHom.kerConj f hf γ (s γ))
    (fun γ δ ↦ ⟨s γ * α γ (s δ) * (s (γ * δ))⁻¹, by
      simp [MonoidHom.mem_ker, hf, hs, c.apply_mul]⟩)
    fun γ δ ε ↦ Subtype.ext (by simp [MonoidHom.coe_kerConj_apply, mul_assoc])
  refine ⟨{ toFun γ := t γ * s γ, map_mul' γ δ := ?_ }, ext fun γ ↦ ?_⟩
  · rw [← ht γ δ]
    simp [MonoidHom.coe_kerConj_apply, mul_assoc]
  · simp [hs, MonoidHom.mem_ker.mp (t γ).property]

/-- **Lifting of gauge transformations.** Assume that the equivariant homomorphism `f` is
surjective, that its kernel is commutative and that the power map of the order of `Γ` is bijective
on the kernel. Then each element that carries the image of `c` under `f` to the image of `c'` lifts
to an element that carries `c` to `c'`. -/
theorem exists_apply_eq_and_smul_eq_of_bijective_pow (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hK : Function.Bijective fun x : f.ker ↦ x ^ Nat.card Γ) (hsurj : Function.Surjective f)
    {c c' : CrossedCocycle α} {h' : H'} (h : h' • c.map f hf = c'.map f hf) :
    ∃ g : H, f g = h' ∧ g • c = c' := by
  obtain ⟨g, rfl⟩ := hsurj h'
  rw [← map_smul f hf g c] at h
  obtain ⟨k, hk, hkc⟩ := exists_mem_ker_smul_eq_of_map_eq hf hK h
  exact ⟨k * g, by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul], by rw [mul_smul, hkc]⟩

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
    obtain ⟨g, -, hg⟩ := exists_apply_eq_and_smul_eq_of_bijective_pow hf hK hsurj hh'
    exact ⟨g, hg⟩

end TauCeti.CrossedCocycle
