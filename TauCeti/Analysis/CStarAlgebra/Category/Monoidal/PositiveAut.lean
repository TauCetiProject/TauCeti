/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Basic
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Positive monoidal automorphisms of the identity functor

In a C*-category with a dagger monoidal structure, the monoidal automorphisms of the identity
functor with positive components form a subgroup `TauCeti.positiveMonoidalAut C` of the commutative
group of all monoidal automorphisms of the identity functor. On a simple object whose endomorphisms
are scalars such an automorphism is a positive real number. If the tensor product is moreover
bilinear over `ℂ` (`CategoryTheory.MonoidalLinear ℂ C`), these numbers are multiplicative for the
constituents of tensor products, so they form a character with values in the positive reals. The
results of this file do not assume bilinearity.

Every positive monoidal automorphism has a unique positive square root, because the square root of a
positive endomorphism is compatible with intertwiners and with tensor products
(`CategoryTheory.End.sqrt_asHom_comp_eq_comp_sqrt_asHom`, `CategoryTheory.End.sqrt_tensorHom`). The
identity is the only positive monoidal automorphism with unitary components.

## Main declarations

* `TauCeti.positiveMonoidalAut`: the subgroup of positive monoidal automorphisms;
* `TauCeti.existsUnique_mul_self_eq_of_mem_positiveMonoidalAut`: unique positive square roots;
* `TauCeti.eq_one_of_mem_positiveMonoidalAut_of_isUnitary`: positive monoidal automorphisms with
  unitary components are trivial.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), no. 2, 22–56, [arXiv:1808.00323](https://arxiv.org/abs/1808.00323), §3.3.
-/

public section

open CategoryTheory MonoidalCategory LaxMonoidalFunctor

universe v u

namespace TauCeti

/-- The component of a product is the product of the components in the endomorphism monoid. -/
private theorem of_autIdApp_mul_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (u v : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) :
    End.of (autIdApp (u * v) X).hom = End.of (autIdApp u X).hom * End.of (autIdApp v X).hom := by
  ext
  rw [autIdApp_mul, Iso.trans_hom, End.mul_asHom]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalCategory C]

variable (C) in
/-- The group of monoidal automorphisms of the identity functor of a C*-category all of whose
components are positive endomorphisms. -/
def positiveMonoidalAut : Subgroup (Aut (LaxMonoidalFunctor.of (𝟭 C))) where
  carrier := {u | ∀ X : C, 0 ≤ End.of (autIdApp u X).hom}
  one_mem' X := by
    rw [autIdApp_one]
    exact zero_le_one (α := End X)
  mul_mem' {u v} hu hv X := by
    rw [of_autIdApp_mul_hom]
    refine Commute.mul_nonneg (hu X) (hv X) (End.ext ?_)
    rw [End.mul_asHom, End.mul_asHom]
    exact autIdApp_hom_naturality u _
  inv_mem' {u} hu X := by
    -- `u⁻¹ = u⁻¹ ≫ u ≫ u⁻¹` is a congruence of the positive component `u`.
    have hd : dagger (autIdApp u X).inv = (autIdApp u X).inv := by
      have h := End.dagger_asHom_of_nonneg (hu X)
      rw [← cancel_mono (autIdApp u X).hom, Iso.inv_hom_id]
      calc
        _ = dagger (autIdApp u X).inv ≫ dagger (autIdApp u X).hom := by rw [h]
        _ = 𝟙 X := by rw [← dagger_comp, Iso.hom_inv_id, dagger_id]
    have := End.comp_comp_dagger_nonneg (autIdApp u X).inv (hu X)
    rw [autIdApp_inv]
    simpa [hd] using this

/-- A monoidal automorphism of the identity functor lies in `positiveMonoidalAut C` exactly when
its components are positive. -/
theorem mem_positiveMonoidalAut_iff {u : Aut (LaxMonoidalFunctor.of (𝟭 C))} :
    u ∈ positiveMonoidalAut C ↔ ∀ X : C, 0 ≤ End.of (autIdApp u X).hom :=
  Iff.rfl

/-- The components of a positive monoidal automorphism are self-adjoint. -/
theorem dagger_autIdApp_hom_of_mem_positiveMonoidalAut {u : Aut (LaxMonoidalFunctor.of (𝟭 C))}
    (hu : u ∈ positiveMonoidalAut C) (X : C) :
    dagger (autIdApp u X).hom = (autIdApp u X).hom :=
  End.dagger_asHom_of_nonneg (hu X)

/-- Positive monoidal automorphisms with the same square are equal. -/
theorem eq_of_mul_self_eq_of_mem_positiveMonoidalAut {u v : Aut (LaxMonoidalFunctor.of (𝟭 C))}
    (hu : u ∈ positiveMonoidalAut C) (hv : v ∈ positiveMonoidalAut C) (h : u * u = v * v) :
    u = v := by
  refine autIdApp_injective (funext fun X ↦ Iso.ext ?_)
  have hX : End.of (autIdApp u X).hom * End.of (autIdApp u X).hom =
      End.of (autIdApp v X).hom * End.of (autIdApp v X).hom := by
    rw [← of_autIdApp_mul_hom, ← of_autIdApp_mul_hom, h]
  exact congrArg End.asHom
    ((CFC.sqrt_unique hX (hu X)).symm.trans (CFC.sqrt_unique rfl (hv X)))

/-- A positive monoidal automorphism with unitary components is the identity. -/
theorem eq_one_of_mem_positiveMonoidalAut_of_isUnitary {u : Aut (LaxMonoidalFunctor.of (𝟭 C))}
    (hu : u ∈ positiveMonoidalAut C) (h : ∀ X : C, IsUnitary (autIdApp u X).hom) : u = 1 := by
  refine eq_of_mul_self_eq_of_mem_positiveMonoidalAut hu (one_mem _)
    (autIdApp_injective (funext fun X ↦ Iso.ext ?_))
  have := (h X).hom_dagger_id
  rw [dagger_autIdApp_hom_of_mem_positiveMonoidalAut hu] at this
  simpa using this

variable [DaggerMonoidalCategory C]

/-- **Positive square roots of positive monoidal automorphisms.** Every positive monoidal
automorphism of the identity functor is the square of a unique positive one. -/
theorem existsUnique_mul_self_eq_of_mem_positiveMonoidalAut
    {u : Aut (LaxMonoidalFunctor.of (𝟭 C))} (hu : u ∈ positiveMonoidalAut C) :
    ∃! v : Aut (LaxMonoidalFunctor.of (𝟭 C)), v ∈ positiveMonoidalAut C ∧ v * v = u := by
  let r (X : C) : X ⟶ X := (CFC.sqrt (End.of (autIdApp u X).hom)).asHom
  have hr (X : C) : r X ≫ r X = (autIdApp u X).hom :=
    congrArg End.asHom (CFC.sqrt_mul_sqrt_self _ (hu X))
  let e (X : C) : X ≅ X :=
    { hom := r X
      inv := (autIdApp u X).inv ≫ r X
      hom_inv_id := by rw [autIdApp_inv_naturality_assoc, hr, Iso.inv_hom_id]
      inv_hom_id := by rw [Category.assoc, hr, Iso.inv_hom_id] }
  let α : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents e fun {X Y} f ↦
    (End.sqrt_asHom_comp_eq_comp_sqrt_asHom (hu X) (hu Y) (autIdApp_hom_naturality u f).symm).symm
  have hm : NatTrans.IsMonoidal α.hom := .of_tensor _ fun X Y ↦ by
    have h : r (X ⊗ Y) = r X ⊗ₘ r Y := by
      simpa [r] using congrArg End.asHom (End.sqrt_tensorHom (hu X) (hu Y))
    -- The tensor comparisons of `𝟭 C` are identities by definition.
    exact (Category.id_comp _).trans (h.trans (Category.comp_id _).symm)
  have hv (X : C) : (autIdApp (autOfIsMonoidal (.of α) hm) X).hom = r X := by
    rw [autIdApp_autOfIsMonoidal]
    rfl
  have hpos : autOfIsMonoidal (.of α) hm ∈ positiveMonoidalAut C := fun X ↦ by
    rw [hv]
    exact CFC.sqrt_nonneg _
  have hsq : autOfIsMonoidal (.of α) hm * autOfIsMonoidal (.of α) hm = u :=
    autIdApp_injective (funext fun X ↦ Iso.ext (by rw [autIdApp_mul, Iso.trans_hom, hv, hr]))
  exact ⟨_, ⟨hpos, hsq⟩, fun w hw ↦
    eq_of_mul_self_eq_of_mem_positiveMonoidalAut hw.1 hpos (hw.2.trans hsq.symm)⟩

end TauCeti
