/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Condensed
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.TorsionFreeQuotient
public import TauCeti.RingTheory.Ideal.ScalarTorsion.Points
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# The torsion-free quotient represents condensed excursion families

Let `k` be a noetherian profinite ring, for instance `ℤ_ℓ`, with total ring of fractions `K`. Let
`Spec H` be an affine group over `k` with an action of a group `Q`, such that `K ⊗ H` has a left
cointegral with value `1` at the unit. If `K` is a field, this means that the group is linearly
reductive over `K`. Let `Γ` be a weakly locally compact monoid, for instance a locally compact
group, with a locally constant homomorphism to `Q`, and let `D → Γ` be a discretization with a
finitely generated group `D` (`TauCeti.CrossedCocycle.IsDiscretization`).

The invariant word algebra of `D` is the algebra of excursion operators of `D`. This file studies
its quotient by the elements that a non-zero-divisor of `k` kills
(`TauCeti.InvariantWordAlgebra.TorsionFreeQuotient`). The points of this quotient in a torsion-free
`k`-algebra `A` are the condensed excursion families of `Γ` with values in `A`. The quotient is
torsion-free, so there is a universal condensed excursion family. It follows that the quotient does
not depend on the discretization. This file does not show that the torsion of the invariant word
algebra is independent of the discretization.

If `k` is a Dedekind domain, then the quotient is flat over `k`, because torsion-free modules over
a Dedekind domain are flat. This is an instance.

## Main definitions

* `TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv`: the bijection between the
  points of the quotient and the condensed excursion families.
* `TauCeti.CrossedCocycle.IsDiscretization.universalExcursionFamily`: the universal condensed
  excursion family.
* `TauCeti.CrossedCocycle.IsDiscretization.torsionFreeQuotientEquiv`: the isomorphism between
  the quotients for two discretizations.

## Main results

* `TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv_comp` and
  `TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv_comp_map`: naturality in the
  algebra of values and in the group. The second includes the inflation from a quotient of `Γ` to a
  larger quotient.
* `TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv_symm_ofCocycle_comp_mk`:
  the point of the family of a condensed crossed cocycle is the evaluation at its restriction.
* `TauCeti.CrossedCocycle.IsDiscretization.existsUnique_map_universalExcursionFamily_eq`: the
  universal property.
* `TauCeti.CrossedCocycle.IsDiscretization.comap_universalExcursionFamily` and
  `TauCeti.CrossedCocycle.IsDiscretization.torsionFreeQuotientEquiv_comp_map`: naturality of the
  universal family and of the isomorphism in the group.
* `TauCeti.CrossedCocycle.IsDiscretization.eq_torsionFreeQuotientEquiv`: the isomorphism for
  two discretizations is the only homomorphism that preserves the universal families.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, the discussion after Proposition VIII.3.7.
-/

public section

noncomputable section

open CategoryTheory TensorProduct
open scoped nonZeroDivisors

universe u v w w' x x' x'' y a

namespace TauCeti.CrossedCocycle.IsDiscretization

open InvariantWordAlgebra

/-- The functor of points of the affine group `Spec H` on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k : Type u} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [CompactSpace k]
  [T2Space k] [IsNoetherianRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q) (g : 𝐏[k, H].obj R),
    𝐏[k, H].map b (φ R x g) = φ T x (𝐏[k, H].map b g)}
  {Γ : Type w} [Monoid Γ] [TopologicalSpace Γ] [WeaklyLocallyCompactSpace Γ] {q : Γ →* Q}
  {D : Type x} [Group D] [Group.FG D] {i : D →* Γ}
  {K : Type y} [CommRing K] [Algebra k K] [IsFractionRing k K] {l : Module.Dual K (K ⊗[k] H)}

section Points

variable (h : IsDiscretization φ q i) (hq : IsLocallyConstant q) (hl : IsLeftCointegral l)
  (hl1 : l 1 = 1) {A B : Type*} [Semiring A] [Algebra k A] [Module.IsTorsionFree k A]
  [Semiring B] [Algebra k B] [Module.IsTorsionFree k B] {n : ℕ}

/-- **The torsion-free quotient represents the condensed excursion families.** For a torsion-free
algebra `A`, the points in `A` of the torsion-free quotient of the invariant word algebra of the
discretization `D` are in bijection with the condensed excursion families of `Γ` with values in `A`.
The family of a point `χ` extends the excursion family of `χ` for `D`
(`comap_torsionFreePointsEquiv`). -/
def torsionFreePointsEquiv :
    (TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A) ≃
      {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A // Θ.IsCondensed} :=
  have : Module.Flat k K := IsLocalization.flat K k⁰
  have hA : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) := by
    rw [show ⇑Algebra.TensorProduct.includeRight = TensorProduct.mk k K A 1 from
      funext fun a ↦ by rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.mk_apply]]
    exact Module.IsTorsionFree.mk_one_injective_of_isFractionRing K
  ((scalarTorsionQuotientPointsEquiv A).trans ExcursionFamily.homEquiv).trans
    (h.excursionFamilyRestrictEquiv hq hl hl1 hA).symm

/-- The condensed family `Θ` is the one of the point `χ` if its restriction to `D` is the excursion
family of `χ`. -/
theorem torsionFreePointsEquiv_eq_iff
    {χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A}
    {Θ : {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A // Θ.IsCondensed}} :
    h.torsionFreePointsEquiv hq hl hl1 χ = Θ ↔
      ExcursionFamily.homEquiv (χ.comp (Ideal.Quotient.mkₐ k _)) = Θ.val.comap i rfl := by
  have : Module.Flat k K := IsLocalization.flat K k⁰
  rw [torsionFreePointsEquiv, Equiv.trans_apply, Equiv.symm_apply_eq,
    excursionFamilyRestrictEquiv_apply, Equiv.trans_apply, scalarTorsionQuotientPointsEquiv_apply]

/-- The condensed family of a point `χ` restricts to the excursion family of `χ` for `D`. -/
@[simp]
theorem comap_torsionFreePointsEquiv (χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A) :
    (h.torsionFreePointsEquiv hq hl hl1 χ).val.comap i rfl =
      ExcursionFamily.homEquiv (χ.comp (Ideal.Quotient.mkₐ k _)) :=
  ((h.torsionFreePointsEquiv_eq_iff hq hl hl1).1 rfl).symm

/-- The value of the condensed family of a point `χ` at a tuple in `D`. -/
@[simp]
theorem torsionFreePointsEquiv_apply_comp
    (χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A)
    (f : invariants 𝐏[k, H] φ hφ n) (γ : Fin n → D) :
    (h.torsionFreePointsEquiv hq hl hl1 χ).val.toAlgHom n f (i ∘ γ) =
      χ (Ideal.Quotient.mk _ (ι 𝐏[k, H] φ hφ (q.comp i) γ f)) := by
  rw [← ExcursionFamily.comap_apply i rfl, comap_torsionFreePointsEquiv]
  simp

/-- The point of a condensed family `Θ` sends the class of `f` at a tuple in `D` to the value of `Θ`
at this tuple. -/
@[simp]
theorem torsionFreePointsEquiv_symm_apply_mk_ι
    (Θ : {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A // Θ.IsCondensed})
    (f : invariants 𝐏[k, H] φ hφ n) (γ : Fin n → D) :
    (h.torsionFreePointsEquiv hq hl hl1).symm Θ
        (Ideal.Quotient.mk _ (ι 𝐏[k, H] φ hφ (q.comp i) γ f)) = Θ.val.toAlgHom n f (i ∘ γ) := by
  rw [← h.torsionFreePointsEquiv_apply_comp hq hl hl1, Equiv.apply_symm_apply]

/-- The bijection is natural in the coefficient algebra. -/
@[simp]
theorem torsionFreePointsEquiv_comp (g : A →ₐ[k] B)
    (χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A) :
    h.torsionFreePointsEquiv hq hl hl1 (g.comp χ) =
      ⟨(h.torsionFreePointsEquiv hq hl hl1 χ).val.map g,
        (h.torsionFreePointsEquiv hq hl hl1 χ).property.map g⟩ := by
  rw [torsionFreePointsEquiv_eq_iff, ← ExcursionFamily.map_comap, comap_torsionFreePointsEquiv,
    ← ExcursionFamily.homEquiv_comp, AlgHom.comp_assoc]

/-- **Compatibility with the evaluation at a crossed cocycle.** The point of the condensed family of
a condensed crossed cocycle `c` of `Γ` is the evaluation at the restriction of `c` to `D`. -/
theorem torsionFreePointsEquiv_symm_ofCocycle_comp_mk {S : CommAlgCat.{a} k}
    [Module.IsTorsionFree k S] {c : CrossedCocycle ((φ S).comp q)}
    (hc : IsCondensedFamily (R := k) (H := H) (A := S) c) :
    ((h.torsionFreePointsEquiv hq hl hl1).symm
      ⟨ExcursionFamily.ofCocycle (hφ := hφ) c, ExcursionFamily.isCondensed_ofCocycle hq hc⟩).comp
        (Ideal.Quotient.mkₐ k _) =
      evalCocycle (c.comapOfEq i (MonoidHom.comp_assoc ..)) := by
  rw [← ExcursionFamily.homEquiv.apply_eq_iff_eq, ← h.comap_torsionFreePointsEquiv hq hl hl1,
    Equiv.apply_symm_apply, ExcursionFamily.comap_ofCocycle, ← Equiv.symm_apply_eq,
    ExcursionFamily.homEquiv_symm_ofCocycle]

variable {Γ' : Type w'} [Monoid Γ'] [TopologicalSpace Γ'] [WeaklyLocallyCompactSpace Γ']
  {q' : Γ' →* Q} {D' : Type x'} [Group D'] [Group.FG D'] {i' : D' →* Γ'}

/-- **Naturality in the group.** Let `i : D →* Γ` and `i' : D' →* Γ'` be discretizations, let
`g : Γ' →* Γ` be a continuous homomorphism over `Q`, and let `g₀ : D' →* D` be a homomorphism with
`i ∘ g₀ = g ∘ i'`. The restriction of condensed families along `g` corresponds to the composition of
points with the homomorphism of torsion-free quotients that `g₀` induces. -/
theorem torsionFreePointsEquiv_comp_map (h' : IsDiscretization φ q' i') (hq' : IsLocallyConstant q')
    {g : Γ' →* Γ} (hg : q.comp g = q') (hgc : Continuous g) {g₀ : D' →* D}
    (hg₀ : i.comp g₀ = g.comp i')
    (χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A) :
    h'.torsionFreePointsEquiv hq' hl hl1 (χ.comp (TorsionFreeQuotient.map _ φ hφ g₀
        (by rw [MonoidHom.comp_assoc, hg₀, ← hg, MonoidHom.comp_assoc]))) =
      ⟨(h.torsionFreePointsEquiv hq hl hl1 χ).val.comap g hg,
        (h.torsionFreePointsEquiv hq hl hl1 χ).property.comap hg hgc⟩ := by
  rw [torsionFreePointsEquiv_eq_iff]
  refine ExcursionFamily.ext_apply fun n f γ ↦ ?_
  have e : (g ∘ i') ∘ γ = i ∘ g₀ ∘ γ := funext fun j ↦ (DFunLike.congr_fun hg₀ (γ j)).symm
  simp [e, torsionFreePointsEquiv_apply_comp]

end Points

section Universal

variable (h : IsDiscretization φ q i) (hq : IsLocallyConstant q)
  (hl : IsLeftCointegral l) (hl1 : l 1 = 1) {A : Type*} [Semiring A] [Algebra k A]
  [Module.IsTorsionFree k A] {n : ℕ}

variable (hφ) in
/-- The universal condensed excursion family of `Γ`. Its values are in the torsion-free quotient of
the invariant word algebra of `D`. -/
def universalExcursionFamily :
    ExcursionFamily 𝐏[k, H] φ hφ q (TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i)) :=
  (h.torsionFreePointsEquiv hq hl hl1 (.id k _)).val

theorem isCondensed_universalExcursionFamily :
    (h.universalExcursionFamily hφ hq hl hl1).IsCondensed :=
  (h.torsionFreePointsEquiv hq hl hl1 (.id k _)).property

/-- The value of the universal condensed family at a tuple in `D` is a generator class. -/
@[simp]
theorem universalExcursionFamily_apply_comp (f : invariants 𝐏[k, H] φ hφ n) (γ : Fin n → D) :
    (h.universalExcursionFamily hφ hq hl hl1).toAlgHom n f (i ∘ γ) =
      Ideal.Quotient.mk _ (ι 𝐏[k, H] φ hφ (q.comp i) γ f) :=
  h.torsionFreePointsEquiv_apply_comp hq hl hl1 _ f γ

/-- The condensed family of a point `χ` is the image of the universal one. -/
theorem coe_torsionFreePointsEquiv (χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A) :
    (h.torsionFreePointsEquiv hq hl hl1 χ).val =
      (h.universalExcursionFamily hφ hq hl hl1).map χ := by
  rw [universalExcursionFamily, ← AlgHom.comp_id χ, torsionFreePointsEquiv_comp, AlgHom.comp_id]

/-- The point of a condensed family `Θ` sends the universal family to `Θ`. -/
@[simp]
theorem map_universalExcursionFamily_torsionFreePointsEquiv_symm
    (Θ : {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A // Θ.IsCondensed}) :
    (h.universalExcursionFamily hφ hq hl hl1).map ((h.torsionFreePointsEquiv hq hl hl1).symm Θ) =
      Θ.val := by
  rw [← coe_torsionFreePointsEquiv, Equiv.apply_symm_apply]

/-- Each condensed excursion family with values in a torsion-free algebra is the image of the
universal one under a unique homomorphism. -/
theorem existsUnique_map_universalExcursionFamily_eq {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A}
    (hΘ : Θ.IsCondensed) :
    ∃! χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A,
      (h.universalExcursionFamily hφ hq hl hl1).map χ = Θ := by
  simpa [← coe_torsionFreePointsEquiv, Subtype.ext_iff] using
    (h.torsionFreePointsEquiv hq hl hl1).bijective.existsUnique ⟨Θ, hΘ⟩

/-- **Naturality of the universal family in the group**, under the hypotheses of
`TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv_comp_map`. The restriction along `g`
of the universal condensed family of `Γ` is the image of the one of `Γ'` under the homomorphism that
`g₀` induces. -/
theorem comap_universalExcursionFamily {Γ' : Type w'} [Monoid Γ'] [TopologicalSpace Γ']
    [WeaklyLocallyCompactSpace Γ'] {q' : Γ' →* Q} {D' : Type x'} [Group D'] [Group.FG D']
    {i' : D' →* Γ'} (h' : IsDiscretization φ q' i') (hq' : IsLocallyConstant q') {g : Γ' →* Γ}
    (hg : q.comp g = q') (hgc : Continuous g) {g₀ : D' →* D} (hg₀ : i.comp g₀ = g.comp i') :
    (h.universalExcursionFamily hφ hq hl hl1).comap g hg =
      (h'.universalExcursionFamily hφ hq' hl hl1).map (TorsionFreeQuotient.map _ φ hφ g₀
        (by rw [MonoidHom.comp_assoc, hg₀, ← hg, MonoidHom.comp_assoc])) := by
  rw [← coe_torsionFreePointsEquiv, ← AlgHom.id_comp (TorsionFreeQuotient.map ..),
    h.torsionFreePointsEquiv_comp_map hq hl hl1 h' hq' hg hgc hg₀, universalExcursionFamily]

end Universal

section Independence

variable (h : IsDiscretization φ q i) {D' : Type x'} [Group D'] [Group.FG D']
  {i' : D' →* Γ} (h' : IsDiscretization φ q i') (hq : IsLocallyConstant q)
  (hl : IsLeftCointegral l) (hl1 : l 1 = 1) {n : ℕ}

/-- Two homomorphisms from the torsion-free quotient to an algebra are equal if they give the same
image of the universal condensed family. The algebra may have torsion. -/
theorem torsionFreeQuotient_hom_ext {A : Type*} [Semiring A] [Algebra k A]
    {χ χ' : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] A}
    (e : (h.universalExcursionFamily hφ hq hl hl1).map χ =
      (h.universalExcursionFamily hφ hq hl hl1).map χ') :
    χ = χ' :=
  Ideal.Quotient.algHom_ext _ <| InvariantWordAlgebra.hom_ext fun γ f ↦ by
    simpa using congrArg (fun Θ ↦ Θ.toAlgHom _ f (i ∘ γ)) e

variable (hφ) in
/-- **Independence of the discretization.** The torsion-free quotients of the invariant word
algebras of two discretizations of `Γ` are isomorphic, by the unique homomorphism that preserves the
universal condensed families. -/
def torsionFreeQuotientEquiv :
    TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) ≃ₐ[k]
      TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i') :=
  .ofAlgHom
    ((h.torsionFreePointsEquiv hq hl hl1).symm
      ⟨_, h'.isCondensed_universalExcursionFamily hq hl hl1⟩)
    ((h'.torsionFreePointsEquiv hq hl hl1).symm
      ⟨_, h.isCondensed_universalExcursionFamily hq hl hl1⟩)
    (h'.torsionFreeQuotient_hom_ext hq hl hl1 (by
      rw [← ExcursionFamily.map_map, map_universalExcursionFamily_torsionFreePointsEquiv_symm,
        map_universalExcursionFamily_torsionFreePointsEquiv_symm, ExcursionFamily.map_id]))
    (h.torsionFreeQuotient_hom_ext hq hl hl1 (by
      rw [← ExcursionFamily.map_map, map_universalExcursionFamily_torsionFreePointsEquiv_symm,
        map_universalExcursionFamily_torsionFreePointsEquiv_symm, ExcursionFamily.map_id]))

/-- The isomorphism of the torsion-free quotients preserves the universal condensed families. -/
@[simp]
theorem map_universalExcursionFamily_torsionFreeQuotientEquiv :
    (h.universalExcursionFamily hφ hq hl hl1).map
        (h.torsionFreeQuotientEquiv hφ h' hq hl hl1 : _ →ₐ[k] _) =
      h'.universalExcursionFamily hφ hq hl hl1 := by
  rw [torsionFreeQuotientEquiv, AlgEquiv.toAlgHom_ofAlgHom,
    map_universalExcursionFamily_torsionFreePointsEquiv_symm]

/-- The isomorphism is the only homomorphism that preserves the universal condensed families. -/
theorem eq_torsionFreeQuotientEquiv {χ : TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i) →ₐ[k]
      TorsionFreeQuotient 𝐏[k, H] φ hφ (q.comp i')}
    (e : (h.universalExcursionFamily hφ hq hl hl1).map χ =
      h'.universalExcursionFamily hφ hq hl hl1) :
    χ = h.torsionFreeQuotientEquiv hφ h' hq hl hl1 :=
  h.torsionFreeQuotient_hom_ext hq hl hl1
    (e.trans (map_universalExcursionFamily_torsionFreeQuotientEquiv ..).symm)

/-- The isomorphism identifies the generator classes at two tuples in `D` and `D'` with the same
image in `Γ`. -/
theorem torsionFreeQuotientEquiv_mk_ι {γ : Fin n → D} {γ' : Fin n → D'} (e : i ∘ γ = i' ∘ γ')
    (f : invariants 𝐏[k, H] φ hφ n) :
    h.torsionFreeQuotientEquiv hφ h' hq hl hl1
        (Ideal.Quotient.mk _ (ι 𝐏[k, H] φ hφ (q.comp i) γ f)) =
      Ideal.Quotient.mk _ (ι 𝐏[k, H] φ hφ (q.comp i') γ' f) := by
  rw [← h.universalExcursionFamily_apply_comp hq hl hl1,
    ← h'.universalExcursionFamily_apply_comp hq hl hl1,
    ← h.map_universalExcursionFamily_torsionFreeQuotientEquiv h' hq hl hl1,
    ExcursionFamily.map_apply, e, AlgEquiv.coe_toAlgHom]

@[simp]
theorem torsionFreeQuotientEquiv_self :
    h.torsionFreeQuotientEquiv hφ h hq hl hl1 = .refl :=
  AlgEquiv.coe_toAlgHom_injective <| by
    rw [AlgEquiv.refl_toAlgHom,
      ← h.eq_torsionFreeQuotientEquiv h hq hl hl1 (ExcursionFamily.map_id _)]

@[simp]
theorem torsionFreeQuotientEquiv_symm :
    (h.torsionFreeQuotientEquiv hφ h' hq hl hl1).symm =
      h'.torsionFreeQuotientEquiv hφ h hq hl hl1 := by
  rw [torsionFreeQuotientEquiv, AlgEquiv.ofAlgHom_symm, torsionFreeQuotientEquiv]

/-- The isomorphisms for three discretizations are compatible. -/
@[simp]
theorem torsionFreeQuotientEquiv_trans {D'' : Type x''} [Group D''] [Group.FG D'']
    {i'' : D'' →* Γ} (h'' : IsDiscretization φ q i'') :
    (h.torsionFreeQuotientEquiv hφ h' hq hl hl1).trans
        (h'.torsionFreeQuotientEquiv hφ h'' hq hl hl1) =
      h.torsionFreeQuotientEquiv hφ h'' hq hl hl1 := by
  refine AlgEquiv.coe_toAlgHom_injective (h.eq_torsionFreeQuotientEquiv h'' hq hl hl1 ?_)
  have e : ((h.torsionFreeQuotientEquiv hφ h' hq hl hl1).trans
      (h'.torsionFreeQuotientEquiv hφ h'' hq hl hl1)).toAlgHom =
      (h'.torsionFreeQuotientEquiv hφ h'' hq hl hl1).toAlgHom.comp
        (h.torsionFreeQuotientEquiv hφ h' hq hl hl1).toAlgHom := AlgHom.ext fun _ ↦ by simp
  rw [e, ← ExcursionFamily.map_map, map_universalExcursionFamily_torsionFreeQuotientEquiv,
    map_universalExcursionFamily_torsionFreeQuotientEquiv]

/-- **Naturality of the isomorphism in the group.** Let `g : Γ' →* Γ` be a continuous homomorphism
over `Q`, and let `g₀ : D₁' →* D` and `g₁ : D₂' →* D'` be homomorphisms of discretizations over `g`.
The isomorphisms for `Γ'` and for `Γ` commute with the homomorphisms that `g₀` and `g₁` induce. -/
theorem torsionFreeQuotientEquiv_comp_map {Γ' : Type w'} [Monoid Γ'] [TopologicalSpace Γ']
    [WeaklyLocallyCompactSpace Γ'] {q' : Γ' →* Q} {D₁' D₂' : Type*} [Group D₁'] [Group.FG D₁']
    [Group D₂'] [Group.FG D₂'] {i₁ : D₁' →* Γ'} {i₂ : D₂' →* Γ'} (h₁ : IsDiscretization φ q' i₁)
    (h₂ : IsDiscretization φ q' i₂) (hq' : IsLocallyConstant q') {g : Γ' →* Γ}
    (hg : q.comp g = q') (hgc : Continuous g) {g₀ : D₁' →* D} (hg₀ : i.comp g₀ = g.comp i₁)
    {g₁ : D₂' →* D'} (hg₁ : i'.comp g₁ = g.comp i₂) :
    (h.torsionFreeQuotientEquiv hφ h' hq hl hl1).toAlgHom.comp (TorsionFreeQuotient.map _ φ hφ g₀
        (by rw [MonoidHom.comp_assoc, hg₀, ← hg, MonoidHom.comp_assoc])) =
      (TorsionFreeQuotient.map _ φ hφ g₁
        (by rw [MonoidHom.comp_assoc, hg₁, ← hg, MonoidHom.comp_assoc])).comp
          (h₁.torsionFreeQuotientEquiv hφ h₂ hq' hl hl1).toAlgHom :=
  h₁.torsionFreeQuotient_hom_ext hq' hl hl1 <| by
    rw [← ExcursionFamily.map_map, ← ExcursionFamily.map_map,
      ← h.comap_universalExcursionFamily hq hl hl1 h₁ hq' hg hgc hg₀, ExcursionFamily.map_comap,
      map_universalExcursionFamily_torsionFreeQuotientEquiv,
      map_universalExcursionFamily_torsionFreeQuotientEquiv,
      h'.comap_universalExcursionFamily hq hl hl1 h₂ hq' hg hgc hg₁]

end Independence

end TauCeti.CrossedCocycle.IsDiscretization
