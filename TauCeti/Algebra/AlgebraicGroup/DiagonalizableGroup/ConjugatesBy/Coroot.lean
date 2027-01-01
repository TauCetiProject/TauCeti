/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.GroupTheory.Automorphism.CyclicQuotient

/-!
# The coroot equation from a normalizing point

Let a diagonalizable group `D(X)` normalize homomorphisms `x, y : 𝔾ₐ → G` to an affine group
through characters `α` and `β`. Let `n = x(b) y(c) t x(d)` be a point of `G` over a nonzero
algebra `B`, with `t` in `D(X)`, and suppose that `n` acts on `D(X)` through an endomorphism `w`
of `X`.

* `BialgHom.ConjugatesBy.mk_apply_eq_of_eq_mul`: if a subgroup `S` of `X` contains `α` and `β`, then
  `w` induces the identity on `X/S`. Here `D(X) → G` is injective on points over `B[X/S]`.
* `BialgHom.ConjugatesBy.existsUnique_cocharacter_of_eq_mul`: if `α` has infinite order, `β` is a
  power of `α`, for instance `α⁻¹`, and `D(X) → G` is injective on points over `B[X/⟨α⟩]`, then
  there is a unique cocharacter `ψ` with `w χ = χ * α ^ (-pairing χ ψ)` for all `χ`. The case
  `w α = α` is not excluded, and `ψ` is then not a coroot.
* `BialgHom.ConjugatesBy.apply_eq_self_or_inv_of_eq_mul`: if moreover `w` is an automorphism, then
  `w α = α` or `w α = α⁻¹`.

Points over the group algebra `B[X/S]` detect the whole subgroup `D(X/S)`, also when it is not
reduced.

## References

These are sources for the formula `s_α(χ) = χ - ⟨χ, α^∨⟩ α` of the coroot `α^∨`.

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11(e).
* B. Conrad, *Reductive group schemes* (2014), Theorem 1.2.7 and Definition 1.2.8 for the coroot,
  and equation (1.3.1) and the proof of Proposition 1.3.2 for the formula.
-/

public section

open TauCeti TauCeti.AdditiveGroup TauCeti.DiagonalizableGroup WithConv

namespace BialgHom.ConjugatesBy

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

variable {R H X : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α β : X}
variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Let `n = x(b) y(c) t x(d)` be a point of a group `G` over a nonzero algebra `B` that acts on
`D(X)` through `w`. If a subgroup `S` of `X` contains the weights of `x` and `y` and `D(X) → G` is
injective on points over `B[X/S]`, then `w` induces the identity on `X/S`. -/
theorem mk_apply_eq_of_eq_mul [Nontrivial B]
    {n : WithConv (H →ₐ[R] B)} {w : X →* X} (hn : π.ConjugatesBy n w)
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β)
    {S : Subgroup X} (hα : α ∈ S) (hβ : β ∈ S)
    (hπ : Function.Injective fun t : WithConv (MonoidAlgebra R X →ₐ[R]
      MonoidAlgebra B (X ⧸ S)) ↦ π.mapDomain t)
    {b c d : B}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (h : n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * π.mapDomain t *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d))) (χ : X) :
    (w χ : X ⧸ S) = χ := by
  let s := groupLikePoint R B (QuotientGroup.mk' S)
  have hs {γ : X} (hγ : γ ∈ S) : s.ofConv (MonoidAlgebra.single γ 1) = 1 := by
    rw [groupLikePoint_ofConv_single, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff γ).mpr hγ,
      map_one, MonoidAlgebra.one_def]
  let φ := IsScalarTower.toAlgHom R B (MonoidAlgebra B (X ⧸ S))
  have he : AlgHom.mapValue φ n = x⟪φ b⟫ * y⟪φ c⟫ * π.mapDomain (AlgHom.mapValue φ t) * x⟪φ d⟫ := by
    simp only [h, map_mul, mapValue_mapDomain_gaPointsMulEquiv_symm, mapDomain_mapValue_apply]
  have hc : Commute (AlgHom.mapValue φ n) (π.mapDomain s) := by
    rw [he]
    exact .mul_left (.mul_left (.mul_left (hx.commute_of_apply_single_eq_one (hs hα) _)
      (hy.commute_of_apply_single_eq_one (hs hβ) _)) ((Commute.all _ _).map π.mapDomain))
        (hx.commute_of_apply_single_eq_one (hs hα) _)
  simpa only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] using
    DFunLike.congr_fun (hn.comp_eq_of_mul_groupLikePoint hπ hc.eq) χ

/-- **The coroot equation.** Let `n = x(b) y(c) t x(d)` be a point of a group `G` over a nonzero
algebra `B` that acts on `D(X)` through `w`. If the weight `α` of `x` has infinite order, the weight
of `y` is a power of `α` and `D(X) → G` is injective on points over `B[X/⟨α⟩]`, then there is a
unique cocharacter `ψ` with `w χ = χ * α ^ (-pairing χ ψ)` for all `χ`. The case `w α = α` is not
excluded, and `ψ` is then not a coroot. -/
theorem existsUnique_cocharacter_of_eq_mul [Nontrivial B]
    {n : WithConv (H →ₐ[R] B)} {w : X →* X} (hn : π.ConjugatesBy n w)
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β)
    (hβ : β ∈ Subgroup.zpowers α) (hα : ¬ IsOfFinOrder α)
    (hπ : Function.Injective fun t : WithConv (MonoidAlgebra R X →ₐ[R]
      MonoidAlgebra B (X ⧸ Subgroup.zpowers α)) ↦ π.mapDomain t)
    {b c d : B}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (h : n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * π.mapDomain t *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d))) :
    ∃! ψ : X →* Multiplicative ℤ, ∀ χ, w χ = χ * α ^ (-pairing χ ψ) := by
  simpa only [pairing_def] using w.existsUnique_apply_eq_mul_zpow_of_quotient_zpowers hα
    (hn.mk_apply_eq_of_eq_mul hx hy (Subgroup.mem_zpowers α) hβ hπ h)

/-- Let `n = x(b) y(c) t x(d)` be a point of a group `G` over a nonzero algebra `B` that acts on
`D(X)` through an automorphism `w`. If the weight `α` of `x` has infinite order, the weight of `y`
is a power of `α` and `D(X) → G` is injective on points over `B[X/⟨α⟩]`, then `w` fixes or inverts
`α`. -/
theorem apply_eq_self_or_inv_of_eq_mul [Nontrivial B]
    {n : WithConv (H →ₐ[R] B)} {w : X ≃* X} (hn : π.ConjugatesBy n w.toMonoidHom)
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β)
    (hβ : β ∈ Subgroup.zpowers α) (hα : ¬ IsOfFinOrder α)
    (hπ : Function.Injective fun t : WithConv (MonoidAlgebra R X →ₐ[R]
      MonoidAlgebra B (X ⧸ Subgroup.zpowers α)) ↦ π.mapDomain t)
    {b c d : B}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (h : n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * π.mapDomain t *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d))) : w α = α ∨ w α = α⁻¹ :=
  MulAut.apply_eq_self_or_inv_of_quotient_zpowers_of_not_isOfFinOrder (w := w) (fun χ ↦ by
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
      hn.mk_apply_eq_of_eq_mul hx hy (Subgroup.mem_zpowers α) hβ hπ h χ) hα

end BialgHom.ConjugatesBy
