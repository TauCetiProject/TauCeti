/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Irreducible subgroups of an affine group

Let `G` be an affine group over `k` and let `Γ` be a subgroup of `G(k)`. The subgroup `Γ` is
**`G`-irreducible** if no proper dynamic parabolic subgroup `P(λ)` of `G` contains it. This file
proves that the condition is invariant under conjugation and that, for a reductive group over a
field, an irreducible subgroup is completely reducible.

Here "proper" refers to the closed subgroup scheme `P(λ)`: it is equal to `G` when its defining Hopf
ideal is zero. If `k` is a field and the rational points of `G` are schematically dense, then it is
enough to look at rational points: `Γ` is irreducible exactly when each `P(λ)(k)` that contains `Γ`
is `G(k)`. This applies when `k` is algebraically closed and `G` is reduced and of finite type.

The conjugacy results follow the model of `Subgroup.IsGCompletelyReducible.map_conj` and
`Subgroup.isGCompletelyReducible_map_conj_iff` for complete reducibility.

## Main definitions

* `Subgroup.IsGIrreducible`: irreducibility of a subgroup of `G(k)`.

## Main results

* `Subgroup.isGIrreducible_map_conj_iff`: invariance under conjugation.
* `Subgroup.isGIrreducible_iff_forall_parabolic_eq_top_of_vanishingIdeal_eq_bot`: the criterion on
  rational points, when they are schematically dense.
* `Subgroup.isGIrreducible_iff_forall_parabolic_eq_top`: the criterion for a reduced group of finite
  type over an algebraically closed field.
* `Subgroup.IsGIrreducible.isGCompletelyReducible`: in a reductive group, irreducible subgroups are
  completely reducible.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §§2 and 6.
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter

namespace Subgroup

section CommRing

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A subgroup `Γ` of `G(k)` is **`G`-irreducible** if each dynamic parabolic subgroup `P(λ)` with
`Γ ≤ P(λ)(k)` is the whole group scheme `G`, that is, its defining Hopf ideal is zero. -/
def IsGIrreducible (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l → parabolicDefiningHopfIdeal l = ⊥

theorem isGIrreducible_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGIrreducible Γ ↔ ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥ :=
  Iff.rfl

/-- A subgroup that contains an irreducible subgroup is irreducible. -/
theorem IsGIrreducible.mono {Γ Δ : Subgroup (WithConv (H →ₐ[k] k))} (h : IsGIrreducible Γ)
    (hΓ : Γ ≤ Δ) : IsGIrreducible Δ :=
  fun l hl ↦ h l (hΓ.trans hl)

/-- A conjugate of an irreducible subgroup is irreducible. -/
theorem IsGIrreducible.map_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsGIrreducible Γ) (g : WithConv (H →ₐ[k] k)) :
    IsGIrreducible (Γ.map (MulAut.conj g).toMonoidHom) := by
  intro l hl
  have hbot := h (l.conjCocharacter g⁻¹) fun x hx ↦ by
    rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      hl (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
  rw [parabolicDefiningHopfIdeal_conjCocharacter] at hbot
  exact HopfIdeal.conjugate_eq_bot_iff.mp hbot

/-- **Irreducibility is invariant under conjugation.** -/
@[simp]
theorem isGIrreducible_map_conj_iff (Γ : Subgroup (WithConv (H →ₐ[k] k)))
    (g : WithConv (H →ₐ[k] k)) :
    IsGIrreducible (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) ↔
      IsGIrreducible Γ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  have h' := h.map_conj g⁻¹
  rw [Subgroup.map_conj_map_conj, inv_mul_cancel, map_one] at h'
  have h1 : (1 : MulAut (WithConv (H →ₐ[k] k))).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun x ↦ MulAut.one_apply _ x
  rwa [h1, Subgroup.map_id] at h'

end CommRing

section Field

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The criterion on rational points.** Let `G` be an affine group over a field whose rational
points are schematically dense. Then `Γ` is irreducible exactly when each `P(λ)(k)` that contains
`Γ` is `G(k)`. -/
theorem isGIrreducible_iff_forall_parabolic_eq_top_of_vanishingIdeal_eq_bot
    (hdense : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥)
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGIrreducible Γ ↔ ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolic k l = ⊤ := by
  refine forall₂_congr fun l _ ↦
    ⟨fun h ↦ l.parabolic_eq_top_of_parabolicDefiningHopfIdeal_eq_bot h k, fun h ↦ ?_⟩
  rw [eq_bot_iff, ← hdense, HopfIdeal.le_vanishingIdeal_iff,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal, h]

/-- The group of all rational points is irreducible if these points are schematically dense. -/
theorem isGIrreducible_top_of_vanishingIdeal_eq_bot
    (hdense : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥) :
    IsGIrreducible (⊤ : Subgroup (WithConv (H →ₐ[k] k))) :=
  (isGIrreducible_iff_forall_parabolic_eq_top_of_vanishingIdeal_eq_bot hdense).mpr
    fun _ ↦ top_le_iff.mp

/-- The criterion on rational points for a reduced affine group of finite type over an
algebraically closed field: `Γ` is irreducible exactly when each `P(λ)(k)` that contains `Γ` is
`G(k)`. -/
theorem isGIrreducible_iff_forall_parabolic_eq_top [IsAlgClosed k] [Algebra.FiniteType k H]
    [IsReduced H] {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGIrreducible Γ ↔ ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolic k l = ⊤ :=
  isGIrreducible_iff_forall_parabolic_eq_top_of_vanishingIdeal_eq_bot HopfIdeal.vanishingIdeal_top

/-- The group of all rational points of a reduced affine group of finite type over an algebraically
closed field is irreducible. -/
@[simp]
theorem isGIrreducible_top [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H] :
    IsGIrreducible (⊤ : Subgroup (WithConv (H →ₐ[k] k))) :=
  isGIrreducible_top_of_vanishingIdeal_eq_bot HopfIdeal.vanishingIdeal_top

end Field

universe u

/-- **Irreducible subgroups are completely reducible.** Let `G` be a reductive group over a field
`k`. If no proper `P(λ)` contains `Γ`, then `Γ` is completely reducible. -/
theorem IsGIrreducible.isGCompletelyReducible {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsGIrreducible Γ) (hH : reductiveCommHopfAlgProperty k H) : IsGCompletelyReducible Γ :=
  isGCompletelyReducible_iff.mpr fun l hl ↦ ⟨1, one_mem _, by
    rw [conjCocharacter_one, hH.levi_eq_top l (h l hl) k]
    exact le_top⟩

end Subgroup
