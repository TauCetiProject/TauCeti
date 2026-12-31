/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.GroupTheory.Subgroup.Elliptic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.GroupTheory.Index.Basic

/-!
# Elliptic subgroups lie in no proper Levi subgroup

Let `J` be an affine group over an infinite field `k`, of any characteristic, and let `N` and `Γ` be
subgroups of `J(k)` with `Γ` elliptic in `N` (`Subgroup.IsEllipticIn`). Let `λ` be a cocharacter of
`J` with values in `N`. If `Γ` lies in the Levi subgroup `Z(λ)`, then `Γ` commutes
with `λ(kˣ)`, so `λ(t)` is central for all `t` in a subgroup of finite index in `kˣ`. A rational
point that commutes with `λ(t)` for infinitely many `t` lies in `Z(λ)`, so `Z(λ) = J(k)`.
Over a finite field this can fail: if `J` has finite type, then `J(k)` is finite and every subgroup
is elliptic.

If `Γ` is moreover completely reducible (`Subgroup.IsGCompletelyReducible`), as the image of a
semisimple Langlands parameter is, and `N` is normal in `J(k)`, then the same holds for the
parabolic subgroups `P(λ)` of the cocharacters `λ` with values in `N`: if `P(λ)` contains `Γ`, then
the Levi subgroup of a conjugate of `λ` by a point of `P(λ)` contains `Γ`. This conjugate has values
in `N` because `N` is normal, so `P(λ) = J(k)`. Complete reducibility cannot be omitted. The upper
triangular matrices in `GL₂(k)` have only scalar centralizers, so they are elliptic, but they form a
proper parabolic subgroup. Normality of `N` cannot be omitted either. In `GL₂` let
`λ(t) = diag(t, 1)` and `N = λ(kˣ)`, and let `Γ` be the conjugate of `N` by a nontrivial unipotent
upper triangular matrix. Then `Γ` is completely reducible and lies in the proper parabolic subgroup
`P(λ)`, and it is elliptic in `N`, because only the identity of `N` commutes with `Γ`.

For a Langlands parameter `J` is the `L`-group and `N` is the dual group. Let `λ` be a cocharacter
of `N`. A parameter can factor through the dynamic subgroup `P(λ)` or `Z(λ)` of `J` only if this
subgroup maps onto the Galois quotient of the `L`-group. The dynamic subgroups with this property
are the parabolic and Levi subgroups of the `L`-group.

## Main results

* `Subgroup.IsEllipticIn.levi_eq_top`: over an infinite field, a subgroup that is elliptic in `N`
  lies in no proper Levi subgroup `Z(λ)`, for the cocharacters `λ` with values in `N`.
* `Subgroup.IsEllipticIn.parabolicDefiningHopfIdeal_eq_bot_of_le_levi`: if `k` is algebraically
  closed, `J` is reduced of finite type and `N` has finite index in `J(k)`, then `Γ ≤ Z(λ)` implies
  that the closed subgroup scheme `P(λ)` is all of `J`, for every cocharacter `λ` of `J`.
* `Subgroup.eq_trivialCocharacter_of_finite_centralizer_of_le_levi`: if the centralizer in `N` is
  finite, and not only finite modulo the centre, then `λ` is trivial.
* `Subgroup.IsEllipticIn.eq_trivialCocharacter_of_le_levi`: if `N` has finite index in `J(k)` and
  only finitely many elements of `N` are central in `J(k)`, then an elliptic subgroup lies in
  `Z(λ)` only for trivial `λ`. Here `λ` need not have values in `N`.
* `Subgroup.IsEllipticIn.parabolic_eq_top`: over an infinite field, if `N` is normal, a completely
  reducible subgroup that is elliptic in `N` lies in no proper parabolic subgroup `P(λ)`, for the
  cocharacters `λ` with values in `N`.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §§2 and 6.
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter

universe u

namespace Subgroup

variable {k H : Type*} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H]
  {Γ N : Subgroup (WithConv (H →ₐ[k] k))}

/-- **Over an infinite field an elliptic subgroup lies in no proper Levi subgroup** for the
cocharacters of `N`. If `Γ` is elliptic in `N` and lies in the Levi subgroup `Z(λ)` of a cocharacter
`λ` with values in `N`, then `Z(λ)` is the whole group. -/
theorem IsEllipticIn.levi_eq_top (h : IsEllipticIn Γ N) {l : H →ₐc[k] LaurentPolynomial k}
    (hl : (pointsHom k l).range ≤ N) (hΓ : Γ ≤ levi k l) : levi k l = ⊤ := by
  have hcomm : (pointsHom k l).range ≤ centralizer (Γ : Set (WithConv (H →ₐ[k] k))) := by
    rintro _ ⟨t, rfl⟩
    exact mem_centralizer_iff.mpr fun γ hγ ↦ (l.commute_pointsHom_of_mem_levi (hΓ hγ) t).eq
  have := h.finiteIndex_comap_center hcomm hl
  -- The parameters with central image form a subgroup of finite index in the infinite group `kˣ`.
  have hinf : ((center (WithConv (H →ₐ[k] k))).comap (pointsHom k l) : Set kˣ).Infinite :=
    Set.infinite_coe_iff.mp (infinite_of_finiteIndex _)
  exact eq_top_iff.mpr fun g _ ↦ l.mem_levi_of_infinite_commute_pointsHom <|
    hinf.mono fun t ht ↦ mem_center_iff.mp (mem_comap.mp ht) g

/-- **A subgroup with finite centralizer lies in no Levi subgroup of a nontrivial cocharacter.**
Over an infinite field let only finitely many elements of `N` commute with `Γ`. If `Γ` lies in the
Levi subgroup `Z(λ)` of a cocharacter `λ` with values in `N`, then `λ` is trivial. -/
theorem eq_trivialCocharacter_of_finite_centralizer_of_le_levi
    (hfin : Finite ↥(centralizer (Γ : Set (WithConv (H →ₐ[k] k))) ⊓ N))
    {l : H →ₐc[k] LaurentPolynomial k} (hl : (pointsHom k l).range ≤ N) (hΓ : Γ ≤ levi k l) :
    l = trivialCocharacter k H := by
  -- The values of `λ` lie in `N` and commute with `Γ`, so there are only finitely many.
  refine (finite_range_pointsHom_iff (algebraMap k k).injective).mp
    ((Set.finite_coe_iff.mp hfin).subset ?_)
  rintro _ ⟨t, rfl⟩
  exact ⟨mem_centralizer_iff.mpr fun γ hγ ↦ (l.commute_pointsHom_of_mem_levi (hΓ hγ) t).eq,
    hl ⟨t, rfl⟩⟩

/-- **The dynamic parabolic of a cocharacter centralized by an elliptic subgroup.** Let `J` be
reduced and of finite type over an algebraically closed field, and let `Γ` be elliptic in a subgroup
of finite index in `J(k)`. If the Levi subgroup `Z(λ)` of a cocharacter `λ` of `J` contains `Γ`,
then `P(λ)` is all of `J`, as a closed subgroup scheme. In characteristic zero `J` is always
reduced. -/
theorem IsEllipticIn.parabolicDefiningHopfIdeal_eq_bot_of_le_levi {k H : Type u} [Field k]
    [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H] [IsReduced H] [Algebra.FiniteType k H]
    {Γ N : Subgroup (WithConv (H →ₐ[k] k))} [N.FiniteIndex] (h : IsEllipticIn Γ N)
    {l : H →ₐc[k] LaurentPolynomial k} (hΓ : Γ ≤ levi k l) : parabolicDefiningHopfIdeal l = ⊥ := by
  refine HopfIdeal.eq_bot_of_quotientPointsSubgroup_eq_top (H := .of k H) (K := k) ?_
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal, eq_top_iff,
    ← h.levi_eq_top ((pointsHom k l).range_le_of_isRootableBy _) hΓ]
  exact levi_le_parabolic

/-- **An elliptic subgroup lies in no Levi subgroup of a nontrivial cocharacter.** Over an infinite
field let `N` have finite index in `J(k)`, with only finitely many elements that are central in
`J(k)`, and let `Γ` be elliptic in `N`. If the Levi subgroup `Z(λ)` of a cocharacter `λ` of `J`
contains `Γ`, then `λ` is trivial. -/
theorem IsEllipticIn.eq_trivialCocharacter_of_le_levi [N.FiniteIndex] (h : IsEllipticIn Γ N)
    (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N)) {l : H →ₐc[k] LaurentPolynomial k}
    (hΓ : Γ ≤ levi k l) : l = trivialCocharacter k H := by
  have hfin := finite_centralizer_inf_iff.mpr ⟨h, hZ⟩
  -- The centralizer of `Γ` is finite, because its intersection with `N` is finite and has finite
  -- index in it.
  have : Finite ↥(centralizer (Γ : Set (WithConv (H →ₐ[k] k)))) := by
    rw [finite_iff_finite_and_finiteIndex (N.subgroupOf _), ← inf_subgroupOf_left,
      (subgroupOfEquivOfLe inf_le_left).toEquiv.finite_iff]
    exact ⟨hfin, inf_subgroupOf_left N _ ▸ inferInstance⟩
  exact eq_trivialCocharacter_of_finite_centralizer_of_le_levi (N := ⊤) (by rwa [inf_top_eq])
    le_top hΓ

/-- **Over an infinite field a completely reducible elliptic subgroup lies in no proper parabolic
subgroup** for the cocharacters of a normal subgroup `N`. If `Γ` is completely reducible, elliptic
in the normal subgroup `N`, and lies in the parabolic subgroup `P(λ)` of a cocharacter `λ` with
values in `N`, then `P(λ)` is the whole group. -/
theorem IsEllipticIn.parabolic_eq_top [N.Normal] (h : IsEllipticIn Γ N)
    (hΓ' : IsGCompletelyReducible Γ) {l : H →ₐc[k] LaurentPolynomial k}
    (hl : (pointsHom k l).range ≤ N) (hΓ : Γ ≤ parabolic k l) : parabolic k l = ⊤ := by
  obtain ⟨p, hp, hpΓ⟩ := isGCompletelyReducible_iff.mp hΓ' l hΓ
  have hl' : (pointsHom k (l.conjCocharacter p)).range ≤ N := by
    rintro _ ⟨t, rfl⟩
    rw [pointsHom_conjCocharacter]
    exact ‹N.Normal›.conj_mem _ (hl ⟨t, rfl⟩) _
  rw [← l.parabolic_conjCocharacter_of_mem_parabolic hp, eq_top_iff, ← h.levi_eq_top hl' hpΓ]
  exact levi_le_parabolic

end Subgroup
