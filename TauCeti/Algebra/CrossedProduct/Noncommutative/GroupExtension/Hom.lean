/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.Lift

/-!
# The middle group of an extension in the crossed product

Let `s` be a normalized section of a group extension `1 → M → E → G → 1`, and let `c` be a crossed
system whose factors are `χ (α (g, h))`, where `α` is the factor set of `s`, and whose
automorphisms satisfy `χ (s g * m * (s g)⁻¹) = c.action g (χ m)`. Each element of `E` is uniquely
`m * s g`. The assignment `m * s g ↦ χ m * [g]` is multiplicative; it is the homomorphism
`GroupExtension.Section.lift` of the pair formed by `χ` and the basis of the crossed product. On a
module over the crossed product given by a semilinear action whose operators are those of the
section, with `M` acting through `χ`, the image of `e` acts as `e`.

## Main definitions

* `GroupExtension.Section.toCrossedProduct`: the multiplicative map from `E` to the crossed
  product.

## Main results

* `GroupExtension.Section.toCrossedProduct_inl_mul`: its value on `m * s g`.
* `GroupExtension.Section.toCrossedProduct_inl`, `GroupExtension.Section.toCrossedProduct_section`:
  its values on the kernel and on the section.
* `GroupExtension.Section.toCrossedProduct_mul_inc`: its commutation with the coefficients.
* `GroupExtension.Section.toAlgHom_toCrossedProduct`: it acts on a semilinear module as `E` does.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
-/

public section

open TauCeti TauCeti.GroupExtension

namespace GroupExtension.Section

variable {k D M E G : Type*} [CommSemiring k] [Semiring D] [Algebra k D]
  [Group M] [Group E] [Group G] {S : GroupExtension M E G}
  (s : S.Section) (hs : s 1 = 1) (χ : M →* Dˣ) (c : CrossedSystem k D G)
  (hconj : ∀ g m, (χ (S.conjAct (s g) m) : D) = c.action g (χ m))
  (hfactor : ∀ g h, (c.factor g h : D) = χ (factorSetFun s (g, h)))

/-- The middle group maps multiplicatively to the crossed product: `m * s g ↦ χ m * [g]`. -/
noncomputable def toCrossedProduct : E →* CrossedSystem.Algebra c :=
  s.lift hs
    ((CrossedSystem.Algebra.inc c : D →* CrossedSystem.Algebra c).comp ((Units.coeHom D).comp χ))
    (CrossedSystem.Algebra.basis c) CrossedSystem.Algebra.basis_one
    (fun g m => by
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, Units.coeHom_apply, hconj,
        CrossedSystem.Algebra.basis_mul_inc])
    (fun g h => by
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, Units.coeHom_apply, ← hfactor,
        CrossedSystem.Algebra.basis_mul_basis])

/-- The kernel maps to the coefficients through `χ`. -/
@[simp]
theorem toCrossedProduct_inl (m : M) :
    s.toCrossedProduct hs χ c hconj hfactor (S.inl m) =
      CrossedSystem.Algebra.inc c (χ m : D) := by
  simp [toCrossedProduct]

/-- The values of the section map to the basis elements. -/
@[simp]
theorem toCrossedProduct_section (g : G) :
    s.toCrossedProduct hs χ c hconj hfactor (s g) = CrossedSystem.Algebra.basis c g := by
  simp [toCrossedProduct]

/-- The value of `toCrossedProduct` on the normal form `m * s g`. -/
theorem toCrossedProduct_inl_mul (m : M) (g : G) :
    s.toCrossedProduct hs χ c hconj hfactor (S.inl m * s g) =
      CrossedSystem.Algebra.inc c (χ m : D) * CrossedSystem.Algebra.basis c g := by
  rw [map_mul, toCrossedProduct_inl, toCrossedProduct_section]

/-- The image of `e` commutes with the coefficients up to the automorphism `ψ e`. -/
theorem toCrossedProduct_mul_inc (ψ : E →* (D ≃ₐ[k] D))
    (haction : ∀ g d, c.action g d = ψ (s g) d)
    (hinl : ∀ m d, ψ (S.inl m) d * χ m = χ m * d) (e : E) (d : D) :
    s.toCrossedProduct hs χ c hconj hfactor e * CrossedSystem.Algebra.inc c d =
      CrossedSystem.Algebra.inc c (ψ e d) * s.toCrossedProduct hs χ c hconj hfactor e := by
  obtain ⟨m, hm⟩ := s.exists_eq_inl_mul_section e
  generalize S.rightHom e = g at hm
  subst hm
  rw [toCrossedProduct_inl_mul, mul_assoc, CrossedSystem.Algebra.basis_mul_inc,
    haction, map_mul ψ, AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, hinl]

variable {V : Type*} [AddCommMonoid V] [Module k V] [Module D V] [IsScalarTower k D V]
  [MulAction E V] (t : CrossedSystem.SemilinearAction c V)

/-- If the operators of a semilinear action are the values of the section and the kernel acts
through `χ`, then the image of `e` acts as `e`. -/
theorem toAlgHom_toCrossedProduct (ht : ∀ g v, t.operator g v = s g • v)
    (hker : ∀ (m : M) (v : V), S.inl m • v = (χ m : D) • v) (e : E) (v : V) :
    t.toAlgHom (s.toCrossedProduct hs χ c hconj hfactor e) v = e • v := by
  obtain ⟨m, hm⟩ := s.exists_eq_inl_mul_section e
  generalize S.rightHom e = g at hm
  subst hm
  rw [toCrossedProduct_inl_mul, ← CrossedSystem.Algebra.smul_def,
    CrossedSystem.SemilinearAction.toAlgHom_smul_basis, ht, mul_smul, hker]

end GroupExtension.Section
