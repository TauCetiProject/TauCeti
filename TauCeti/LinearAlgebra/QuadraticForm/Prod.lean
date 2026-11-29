/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Structural isometries and special orthogonal groups of quadratic-map products

The orthogonal product `(Q₁, Q₂) ↦ Q₁.prod Q₂` is linear in the pair of quadratic maps
(`QuadraticMap.prodLinear`).

Mathlib records the commutativity isometries of `QuadraticMap.prod`
(`QuadraticMap.IsometryEquiv.prodComm` and `QuadraticMap.IsometryEquiv.prodProdProdComm`). This
file adds the two remaining structural ones: the associator, and the deletion of a factor whose
module is trivial. Together with `QuadraticMap.IsometryEquiv.prodComm` they are what makes
orthogonal sum a commutative monoid operation on isometry classes of quadratic forms; the
left-commutativity isometry `Q₁ ⊕ (Q₂ ⊕ Q₃) ≅ Q₂ ⊕ (Q₁ ⊕ Q₃)` is recorded as a composite of them.
For an orthogonal sum `QuadraticMap.pi` indexed by `Fin (n + 1)`, splitting off the first summand
is likewise isometric, which lets such a sum be assembled one summand at a time; reindexing an
orthogonal sum along an equivalence of its index types is isometric; and so is deleting the
summands of an orthogonal sum that are carried by trivial modules.

For a quadratic form over a commutative ring, it also records the isometry associated to a
direct-sum decomposition of the underlying module that is orthogonal for the polar form, and for an
isometry `f : Q_W →qᵢ Q_V` out of a finite-dimensional nondegenerate quadratic space over a field of
characteristic not two, the induced splitting `Q_W ⊥ Q_V|_{(range f)^⊥} ≃qᵢ Q_V` and stabilizer
embedding `SO(Q_W) →* SO(Q_V)`.

Finally, it embeds the product of the orthogonal groups of two quadratic maps with a common
codomain into the orthogonal group of their orthogonal sum, acting componentwise, and identifies
the image: an orthogonal transformation of `Q₁.prod Q₂` is such an orthogonal sum exactly when it
maps each summand into itself. No finiteness is needed for this, since a linear automorphism of
`M₁ × M₂` preserving both summands is automatically a product of automorphisms of the summands.
For finite free modules the determinant of an orthogonal sum is the product of the determinants,
so the embedding restricts to the special orthogonal groups. Concatenating orthogonal families of
the two summands gives an orthogonal family of the orthogonal sum.

## Main definitions

* `QuadraticMap.prodLinear`: the orthogonal product `(Q₁, Q₂) ↦ Q₁.prod Q₂`, as a linear map.
* `QuadraticMap.Isometry.prodMap`: the product `f₁.prodMap f₂` of two quadratic isometries.
* `QuadraticMap.IsometryEquiv.prodAssoc`: `LinearEquiv.prodAssoc` is isometric.
* `QuadraticMap.IsometryEquiv.prodLeftComm`: exchanging the first two factors of
  `Q₁ ⊕ (Q₂ ⊕ Q₃)` is isometric.
* `QuadraticMap.IsometryEquiv.uniqueProd` and `QuadraticMap.IsometryEquiv.prodUnique`:
  `LinearEquiv.uniqueProd` and `LinearEquiv.prodUnique` are isometric.
* `QuadraticMap.IsometryEquiv.consPi`: `Fin.consLinearEquiv` is isometric.
* `QuadraticMap.IsometryEquiv.piCongrLeft`: `LinearEquiv.piCongrLeft` is isometric.
* `QuadraticMap.IsometryEquiv.piSubtype`: deleting the summands of an orthogonal sum that are
  carried by trivial modules is isometric.
* `QuadraticMap.IsometryEquiv.prodRestrictOrthogonal`: an orthogonal direct sum is isometric to
  the original form.
* `QuadraticMap.Isometry.prodOrthogonalEquiv`: the orthogonal splitting
  `Q_W ⊥ Q_V|_{(range f)^⊥} ≃qᵢ Q_V` induced by an isometry `f : Q_W →qᵢ Q_V`.
* `QuadraticMap.Isometry.stabilizerHom`: the stabilizer embedding `SO(Q_W) →* SO(Q_V)` extending
  by the identity on `(range f)^⊥`.
* `QuadraticMap.orthogonalGroupProd`: the orthogonal sum `O(Q₁) × O(Q₂) →* O(Q₁.prod Q₂)`.
* `QuadraticMap.specialOrthogonalGroupProd`: its restriction
  `SO(Q₁) × SO(Q₂) →* SO(Q₁.prod Q₂)`.
* `QuadraticMap.specialOrthogonalGroupProdInl`: first-summand inclusion `SO(Q₁) →* SO(Q₁.prod Q₂)`.

## Main results

* `QuadraticMap.orthogonalGroupProd_injective`,
  `QuadraticMap.specialOrthogonalGroupProd_injective`, and
  `QuadraticMap.specialOrthogonalGroupProdInl_injective`: injectivity of product embeddings.
* `QuadraticMap.mem_range_orthogonalGroupProd_iff`: the image of `orthogonalGroupProd` is exactly
  the subgroup of orthogonal transformations of `Q₁.prod Q₂` preserving both summands.
* `QuadraticMap.mem_range_specialOrthogonalGroupProd_iff`: the image of
  `specialOrthogonalGroupProd` consists of the special orthogonal transformations preserving both
  summands whose two diagonal blocks have determinant one.
* `QuadraticMap.det_orthogonalGroupProd`: the determinant of an orthogonal sum is the product of
  the determinants.
* Naturality, left- and right-unit, associativity, and symmetry coherences of
  `orthogonalGroupProd` and `specialOrthogonalGroupProd` under `IsometryEquiv.prod`,
  `IsometryEquiv.uniqueProd`, `IsometryEquiv.prodUnique`, `IsometryEquiv.prodAssoc`, and
  `IsometryEquiv.prodComm`.
* `QuadraticMap.equivalent_pi_succ_prod`, `QuadraticMap.equivalent_pi_zero_prod`: splitting off
  the first summand of an orthogonal sum indexed by `Fin (n + 1)`, and deleting an empty one, next
  to a further orthogonal summand.
* `QuadraticMap.isOrthoᵢ_associated_prod`: orthogonal families of the summands concatenate to an
  orthogonal family of `Q₁.prod Q₂`.
* `QuadraticMap.polar_pi_single_left`, `QuadraticMap.polar_pi_single_right`,
  `QuadraticMap.nondegenerate_polarBilin_prod_iff`,
  `QuadraticMap.nondegenerate_polarBilin_pi_iff`,
  `QuadraticMap.orthogonal_polarBilin_range_inl`,
  `QuadraticMap.orthogonalRangeInlEquiv`: single-summand polarization, nondegeneracy of
  the polar form of an orthogonal product or finite orthogonal sum, and identification of the
  orthogonal complement of the first summand.
* `QuadraticMap.Isometry.isCompl_orthogonal_range`,
  `QuadraticMap.Isometry.ext_of_prodOrthogonalEquiv`,
  `QuadraticMap.Isometry.ext_specialOrthogonalGroup`,
  `QuadraticMap.Isometry.stabilizerHom_injective`,
  `QuadraticMap.Isometry.mem_range_stabilizerHom_iff`,
  `QuadraticMap.Isometry.specialOrthogonalGroupCongr_stabilizerHom`,
  `QuadraticMap.Isometry.stabilizerHom_inl`: complementarity, extensionality, injectivity,
  pointwise-fixer image, intertwining, and first-summand product formula for
  `Isometry.stabilizerHom`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §43.
-/

public section

namespace QuadraticMap

section Smul

variable {R S M₁ M₂ P : Type*} [CommSemiring R] [Monoid S]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid P]
  [Module R M₁] [Module R M₂] [Module R P]
  [DistribMulAction S P] [SMulCommClass S R P]

/-- Scaling an orthogonal product scales both of its factors. -/
@[simp]
theorem smul_prod (c : S) (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    c • Q₁.prod Q₂ = (c • Q₁).prod (c • Q₂) := by
  ext x
  simp [smul_add]

end Smul

section Linear

variable (R M₁ M₂ P : Type*) [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid P] [Module R M₁] [Module R M₂] [Module R P]

/-- The orthogonal product `(Q₁, Q₂) ↦ Q₁.prod Q₂` of quadratic maps, as a linear map. -/
def prodLinear : QuadraticMap R M₁ P × QuadraticMap R M₂ P →ₗ[R] QuadraticMap R (M₁ × M₂) P where
  toFun Q := Q.1.prod Q.2
  map_add' _ _ := by
    ext
    simp only [prod_apply, Prod.fst_add, Prod.snd_add, add_apply]
    abel
  map_smul' _ _ := by
    ext
    simp

variable {R M₁ M₂ P}

/-- Unfolding `QuadraticMap.prodLinear`. -/
@[simp]
theorem prodLinear_apply (Q : QuadraticMap R M₁ P × QuadraticMap R M₂ P) :
    prodLinear R M₁ M₂ P Q = Q.1.prod Q.2 :=
  (rfl)

/-- Orthogonal products of quadratic maps are equal exactly when their factors are. -/
@[simp]
theorem prod_inj {Q₁ Q₁' : QuadraticMap R M₁ P} {Q₂ Q₂' : QuadraticMap R M₂ P} :
    Q₁.prod Q₂ = Q₁'.prod Q₂' ↔ Q₁ = Q₁' ∧ Q₂ = Q₂' := by
  refine ⟨fun h ↦ ⟨ext fun x ↦ ?_, ext fun y ↦ ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · simpa using congr($h (x, 0))
  · simpa using congr($h (0, y))

/-- The orthogonal product of two zero quadratic maps is zero. -/
@[simp]
theorem zero_prod_zero : (0 : QuadraticMap R M₁ P).prod (0 : QuadraticMap R M₂ P) = 0 := by
  ext
  simp

/-- An orthogonal product of quadratic maps vanishes exactly when both factors do. -/
@[simp]
theorem prod_eq_zero_iff {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P} :
    Q₁.prod Q₂ = 0 ↔ Q₁ = 0 ∧ Q₂ = 0 := by
  rw [← zero_prod_zero, prod_inj]

/-- The orthogonal product of a nonzero quadratic map with any quadratic map is nonzero. -/
theorem prod_ne_zero_left {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P} (h : Q₁ ≠ 0) :
    Q₁.prod Q₂ ≠ 0 :=
  fun h' ↦ h (prod_eq_zero_iff.mp h').1

/-- The orthogonal product of any quadratic map with a nonzero quadratic map is nonzero. -/
theorem prod_ne_zero_right {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P} (h : Q₂ ≠ 0) :
    Q₁.prod Q₂ ≠ 0 :=
  fun h' ↦ h (prod_eq_zero_iff.mp h').2

/-- The orthogonal products of members of two submodules of quadratic maps are the span of the
orthogonal products `Q ⊕ 0` and `0 ⊕ Q'` with `Q` and `Q'` in the respective submodules: this is
the image of their product submodule under `QuadraticMap.prodLinear`. -/
theorem mem_span_range_sumElim_prod_iff {ι κ : Type*} {Q₁ : ι → QuadraticMap R M₁ P}
    {Q₂ : κ → QuadraticMap R M₂ P} {Q : QuadraticMap R (M₁ × M₂) P} :
    Q ∈ Submodule.span R (Set.range
        (Sum.elim (fun i ↦ (Q₁ i).prod 0) fun j ↦ (0 : QuadraticMap R M₁ P).prod (Q₂ j))) ↔
      ∃ Q₁' ∈ Submodule.span R (Set.range Q₁), ∃ Q₂' ∈ Submodule.span R (Set.range Q₂),
        Q₁'.prod Q₂' = Q := by
  have hspan : Submodule.span R (Set.range
      (Sum.elim (fun i ↦ (Q₁ i).prod 0) fun j ↦ (0 : QuadraticMap R M₁ P).prod (Q₂ j))) =
      ((Submodule.span R (Set.range Q₁)).prod (Submodule.span R (Set.range Q₂))).map
        (prodLinear R M₁ M₂ P) := by
    rw [← LinearMap.span_inl_union_inr, Submodule.map_span, Set.image_union, ← Set.range_comp,
      ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, Set.Sum.elim_range]
    simp [Function.comp_def]
  rw [hspan, Submodule.mem_map]
  constructor
  · rintro ⟨⟨Q₁', Q₂'⟩, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨Q₁', h₁, Q₂', h₂, rfl⟩
  · rintro ⟨Q₁', h₁, Q₂', h₂, rfl⟩
    exact ⟨(Q₁', Q₂'), ⟨h₁, h₂⟩, rfl⟩

section SumElim

variable {ι κ : Type*} {Q₁ : ι → QuadraticMap R M₁ P} {Q₂ : κ → QuadraticMap R M₂ P}

/-- `Q ⊕ 0` lies in the span of the orthogonal products `Q₁ i ⊕ 0` and `0 ⊕ Q₂ j` exactly when
`Q` lies in the span of the `Q₁ i`. -/
theorem prod_zero_mem_span_range_sumElim_prod_iff {Q : QuadraticMap R M₁ P} :
    Q.prod 0 ∈ Submodule.span R (Set.range
        (Sum.elim (fun i ↦ (Q₁ i).prod 0) fun j ↦ (0 : QuadraticMap R M₁ P).prod (Q₂ j))) ↔
      Q ∈ Submodule.span R (Set.range Q₁) := by
  rw [mem_span_range_sumElim_prod_iff]
  refine ⟨fun ⟨_, h₁, _, _, h⟩ ↦ (prod_inj.1 h).1 ▸ h₁, fun h ↦ ⟨Q, h, 0, zero_mem _, rfl⟩⟩

/-- `0 ⊕ Q` lies in the span of the orthogonal products `Q₁ i ⊕ 0` and `0 ⊕ Q₂ j` exactly when
`Q` lies in the span of the `Q₂ j`. -/
theorem zero_prod_mem_span_range_sumElim_prod_iff {Q : QuadraticMap R M₂ P} :
    (0 : QuadraticMap R M₁ P).prod Q ∈ Submodule.span R (Set.range
        (Sum.elim (fun i ↦ (Q₁ i).prod 0) fun j ↦ (0 : QuadraticMap R M₁ P).prod (Q₂ j))) ↔
      Q ∈ Submodule.span R (Set.range Q₂) := by
  rw [mem_span_range_sumElim_prod_iff]
  refine ⟨fun ⟨_, _, _, h₂, h⟩ ↦ (prod_inj.1 h).2 ▸ h₂, fun h ↦ ⟨0, zero_mem _, Q, h, rfl⟩⟩

end SumElim

end Linear

variable {R M₁ M₂ M₃ P : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [AddCommMonoid P] [Module R M₁] [Module R M₂] [Module R M₃] [Module R P]

/-- `LinearEquiv.prodAssoc` is isometric. -/
def IsometryEquiv.prodAssoc (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P)
    (Q₃ : QuadraticMap R M₃ P) :
    ((Q₁.prod Q₂).prod Q₃).IsometryEquiv (Q₁.prod (Q₂.prod Q₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc R M₁ M₂ M₃
  map_app' _ := by simp [add_assoc]

/-- The forward map of `QuadraticMap.IsometryEquiv.prodAssoc`. -/
@[simp]
theorem IsometryEquiv.prodAssoc_apply (Q₁ : QuadraticMap R M₁ P)
    (Q₂ : QuadraticMap R M₂ P) (Q₃ : QuadraticMap R M₃ P) (m : (M₁ × M₂) × M₃) :
    IsometryEquiv.prodAssoc Q₁ Q₂ Q₃ m = (m.1.1, m.1.2, m.2) := by
  -- Expose the underlying linear equivalence so its public application lemma applies.
  change LinearEquiv.prodAssoc R M₁ M₂ M₃ m = _
  exact Equiv.prodAssoc_apply M₁ M₂ M₃ m

/-- The inverse map of `QuadraticMap.IsometryEquiv.prodAssoc`. -/
@[simp]
theorem IsometryEquiv.prodAssoc_symm_apply (Q₁ : QuadraticMap R M₁ P)
    (Q₂ : QuadraticMap R M₂ P) (Q₃ : QuadraticMap R M₃ P) (m : M₁ × M₂ × M₃) :
    (IsometryEquiv.prodAssoc Q₁ Q₂ Q₃).symm m = ((m.1, m.2.1), m.2.2) :=
  (IsometryEquiv.prodAssoc Q₁ Q₂ Q₃).symm_apply_eq.mpr
    (IsometryEquiv.prodAssoc_apply Q₁ Q₂ Q₃ ((m.1, m.2.1), m.2.2)).symm

/-- Exchanging the first two factors of an iterated orthogonal product is isometric:
`Q₁ ⊕ (Q₂ ⊕ Q₃) ≅ Q₂ ⊕ (Q₁ ⊕ Q₃)`. It lets a summand be moved past others to its place in an
orthogonal sum. -/
def IsometryEquiv.prodLeftComm (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P)
    (Q₃ : QuadraticMap R M₃ P) :
    (Q₁.prod (Q₂.prod Q₃)).IsometryEquiv (Q₂.prod (Q₁.prod Q₃)) :=
  (prodAssoc Q₁ Q₂ Q₃).symm.trans
    (((prodComm Q₁ Q₂).prod (IsometryEquiv.refl Q₃)).trans (prodAssoc Q₂ Q₁ Q₃))

/-- The forward map of `QuadraticMap.IsometryEquiv.prodLeftComm`. -/
@[simp]
theorem IsometryEquiv.prodLeftComm_apply (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P)
    (Q₃ : QuadraticMap R M₃ P) (m : M₁ × M₂ × M₃) :
    IsometryEquiv.prodLeftComm Q₁ Q₂ Q₃ m = (m.2.1, m.1, m.2.2) :=
  -- Mathlib has no application lemma for `IsometryEquiv.trans`; the first two factors of the
  -- composite reassociate and swap `m` to `((m.2.1, m.1), m.2.2)` by unfolding.
  prodAssoc_apply Q₂ Q₁ Q₃ ((m.2.1, m.1), m.2.2)

/-- `LinearEquiv.uniqueProd` is isometric: a factor carried by a trivial module may be deleted
from an orthogonal product. -/
def IsometryEquiv.uniqueProd [Unique M₁] (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    (Q₁.prod Q₂).IsometryEquiv Q₂ where
  toLinearEquiv := LinearEquiv.uniqueProd
  map_app' m := by simp [Subsingleton.elim m.1 0]

/-- The forward map of `QuadraticMap.IsometryEquiv.uniqueProd`. -/
@[simp]
theorem IsometryEquiv.uniqueProd_apply [Unique M₁] (Q₁ : QuadraticMap R M₁ P)
    (Q₂ : QuadraticMap R M₂ P) (m : M₁ × M₂) :
    IsometryEquiv.uniqueProd Q₁ Q₂ m = m.2 := by
  -- Expose the underlying linear equivalence so its public application lemma applies.
  change LinearEquiv.uniqueProd (R := R) (M := M₂) (M₂ := M₁) m = _
  exact LinearEquiv.uniqueProd_apply m

/-- The inverse map of `QuadraticMap.IsometryEquiv.uniqueProd`. -/
@[simp]
theorem IsometryEquiv.uniqueProd_symm_apply [Unique M₁] (Q₁ : QuadraticMap R M₁ P)
    (Q₂ : QuadraticMap R M₂ P) (m : M₂) :
    (IsometryEquiv.uniqueProd Q₁ Q₂).symm m = (default, m) :=
  (IsometryEquiv.uniqueProd Q₁ Q₂).symm_apply_eq.mpr
    (IsometryEquiv.uniqueProd_apply Q₁ Q₂ (default, m)).symm

/-- `LinearEquiv.prodUnique` is isometric: a right factor carried by a trivial module may be
deleted from an orthogonal product. -/
def IsometryEquiv.prodUnique [Unique M₂] (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    (Q₁.prod Q₂).IsometryEquiv Q₁ where
  toLinearEquiv := LinearEquiv.prodUnique
  map_app' m := by simp [Subsingleton.elim m.2 0]

/-- The forward map of `QuadraticMap.IsometryEquiv.prodUnique`. -/
@[simp]
theorem IsometryEquiv.prodUnique_apply [Unique M₂] (Q₁ : QuadraticMap R M₁ P)
    (Q₂ : QuadraticMap R M₂ P) (m : M₁ × M₂) :
    IsometryEquiv.prodUnique Q₁ Q₂ m = m.1 := by
  -- Expose the underlying linear equivalence so its public application lemma applies.
  change LinearEquiv.prodUnique (R := R) (M := M₁) (M₂ := M₂) m = _
  exact LinearEquiv.prodUnique_apply m

/-- The inverse map of `QuadraticMap.IsometryEquiv.prodUnique`. -/
@[simp]
theorem IsometryEquiv.prodUnique_symm_apply [Unique M₂] (Q₁ : QuadraticMap R M₁ P)
    (Q₂ : QuadraticMap R M₂ P) (m : M₁) :
    (IsometryEquiv.prodUnique Q₁ Q₂).symm m = (m, default) :=
  (IsometryEquiv.prodUnique Q₁ Q₂).symm_apply_eq.mpr
    (IsometryEquiv.prodUnique_apply Q₁ Q₂ (m, default)).symm

/-- Construct a quadratic isometry between orthogonal products from quadratic isometries of the two
factors. -/
def Isometry.prodMap {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    {Q₁' : QuadraticMap R N₁ P} {Q₂' : QuadraticMap R N₂ P}
    (f₁ : Q₁ →qᵢ Q₁') (f₂ : Q₂ →qᵢ Q₂') :
    Q₁.prod Q₂ →qᵢ Q₁'.prod Q₂' where
  toLinearMap := f₁.toLinearMap.prodMap f₂.toLinearMap
  map_app' x := by simp

/-- Evaluating `QuadraticMap.Isometry.prodMap` applies the two factor isometries componentwise. -/
@[simp]
theorem Isometry.prodMap_apply {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    {Q₁' : QuadraticMap R N₁ P} {Q₂' : QuadraticMap R N₂ P}
    (f₁ : Q₁ →qᵢ Q₁') (f₂ : Q₂ →qᵢ Q₂') (x : M₁ × M₂) :
    f₁.prodMap f₂ x = (f₁ x.1, f₂ x.2) :=
  (rfl)

/-- Composing `QuadraticMap.Isometry.prodMap` with the left summand inclusion factors through the
left isometry. -/
@[simp]
theorem Isometry.prodMap_comp_inl {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    {Q₁' : QuadraticMap R N₁ P} {Q₂' : QuadraticMap R N₂ P}
    (f₁ : Q₁ →qᵢ Q₁') (f₂ : Q₂ →qᵢ Q₂') :
    (f₁.prodMap f₂).comp (Isometry.inl Q₁ Q₂) = (Isometry.inl Q₁' Q₂').comp f₁ :=
  Isometry.ext fun _ ↦ by simp

/-- Composing `QuadraticMap.Isometry.prodMap` with the right summand inclusion factors through the
right isometry. -/
@[simp]
theorem Isometry.prodMap_comp_inr {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    {Q₁' : QuadraticMap R N₁ P} {Q₂' : QuadraticMap R N₂ P}
    (f₁ : Q₁ →qᵢ Q₁') (f₂ : Q₂ →qᵢ Q₂') :
    (f₁.prodMap f₂).comp (Isometry.inr Q₁ Q₂) = (Isometry.inr Q₁' Q₂').comp f₂ :=
  Isometry.ext fun _ ↦ by simp

/-- Evaluating a product of isometric equivalences applies the two equivalences componentwise. -/
@[simp]
theorem IsometryEquiv.prod_apply {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    {Q₁' : QuadraticMap R N₁ P} {Q₂' : QuadraticMap R N₂ P}
    (e₁ : Q₁.IsometryEquiv Q₁') (e₂ : Q₂.IsometryEquiv Q₂') (x : M₁ × M₂) :
    e₁.prod e₂ x = (e₁ x.1, e₂ x.2) := by
  rw [← IsometryEquiv.coe_toLinearEquiv]
  simp

/-- The quadratic isometry underlying a product of isometric equivalences is the product of their
underlying quadratic isometries. -/
@[simp]
theorem IsometryEquiv.toIsometry_prod {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    {Q₁' : QuadraticMap R N₁ P} {Q₂' : QuadraticMap R N₂ P}
    (e₁ : Q₁.IsometryEquiv Q₁') (e₂ : Q₂.IsometryEquiv Q₂') :
    (e₁.prod e₂).toIsometry = e₁.toIsometry.prodMap e₂.toIsometry :=
  Isometry.ext fun _ ↦ by simp

section prodProdProdComm

variable {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂] [Module R N₁] [Module R N₂]
  (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) (Q₃ : QuadraticMap R N₁ P)
  (Q₄ : QuadraticMap R N₂ P)

/-- `QuadraticMap.IsometryEquiv.prodProdProdComm` carries the first summand of
`(Q₁ ⊕ Q₂) ⊕ (Q₃ ⊕ Q₄)` to the first summand of `(Q₁ ⊕ Q₃) ⊕ (Q₂ ⊕ Q₄)`. -/
@[simp]
theorem IsometryEquiv.prodProdProdComm_comp_inl_comp_inl :
    (prodProdProdComm Q₁ Q₂ Q₃ Q₄).toIsometry.comp
      ((Isometry.inl (Q₁.prod Q₂) (Q₃.prod Q₄)).comp (Isometry.inl Q₁ Q₂)) =
      (Isometry.inl (Q₁.prod Q₃) (Q₂.prod Q₄)).comp (Isometry.inl Q₁ Q₃) :=
  Isometry.ext fun _ ↦ by simp

/-- `QuadraticMap.IsometryEquiv.prodProdProdComm` carries the second summand of
`(Q₁ ⊕ Q₂) ⊕ (Q₃ ⊕ Q₄)` to the third summand of `(Q₁ ⊕ Q₃) ⊕ (Q₂ ⊕ Q₄)`. -/
@[simp]
theorem IsometryEquiv.prodProdProdComm_comp_inl_comp_inr :
    (prodProdProdComm Q₁ Q₂ Q₃ Q₄).toIsometry.comp
      ((Isometry.inl (Q₁.prod Q₂) (Q₃.prod Q₄)).comp (Isometry.inr Q₁ Q₂)) =
      (Isometry.inr (Q₁.prod Q₃) (Q₂.prod Q₄)).comp (Isometry.inl Q₂ Q₄) :=
  Isometry.ext fun _ ↦ by simp

/-- `QuadraticMap.IsometryEquiv.prodProdProdComm` carries the third summand of
`(Q₁ ⊕ Q₂) ⊕ (Q₃ ⊕ Q₄)` to the second summand of `(Q₁ ⊕ Q₃) ⊕ (Q₂ ⊕ Q₄)`. -/
@[simp]
theorem IsometryEquiv.prodProdProdComm_comp_inr_comp_inl :
    (prodProdProdComm Q₁ Q₂ Q₃ Q₄).toIsometry.comp
      ((Isometry.inr (Q₁.prod Q₂) (Q₃.prod Q₄)).comp (Isometry.inl Q₃ Q₄)) =
      (Isometry.inl (Q₁.prod Q₃) (Q₂.prod Q₄)).comp (Isometry.inr Q₁ Q₃) :=
  Isometry.ext fun _ ↦ by simp

/-- `QuadraticMap.IsometryEquiv.prodProdProdComm` carries the fourth summand of
`(Q₁ ⊕ Q₂) ⊕ (Q₃ ⊕ Q₄)` to the fourth summand of `(Q₁ ⊕ Q₃) ⊕ (Q₂ ⊕ Q₄)`. -/
@[simp]
theorem IsometryEquiv.prodProdProdComm_comp_inr_comp_inr :
    (prodProdProdComm Q₁ Q₂ Q₃ Q₄).toIsometry.comp
      ((Isometry.inr (Q₁.prod Q₂) (Q₃.prod Q₄)).comp (Isometry.inr Q₃ Q₄)) =
      (Isometry.inr (Q₁.prod Q₃) (Q₂.prod Q₄)).comp (Isometry.inr Q₂ Q₄) :=
  Isometry.ext fun _ ↦ by simp

end prodProdProdComm

/-- `Fin.consLinearEquiv` is isometric: an orthogonal sum indexed by `Fin (n + 1)` is the orthogonal
product of its first summand with the orthogonal sum of the remaining ones. -/
def IsometryEquiv.consPi {n : ℕ} {M : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P) :
    ((Q 0).prod (QuadraticMap.pi fun i : Fin n ↦ Q i.succ)).IsometryEquiv (QuadraticMap.pi Q) where
  toLinearEquiv := Fin.consLinearEquiv R M
  map_app' x := by simp [Fin.sum_univ_succ]

/-- The forward map of `QuadraticMap.IsometryEquiv.consPi`. -/
@[simp]
theorem IsometryEquiv.consPi_apply {n : ℕ} {M : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P) (x : M 0) (y : ∀ i : Fin n, M i.succ) :
    IsometryEquiv.consPi Q (x, y) = Fin.cons x y :=
  (rfl)

/-- Splitting off the first summand of an orthogonal sum indexed by `Fin (n + 1)` that sits next to
a further summand `A`. -/
theorem equivalent_pi_succ_prod {n : ℕ} {M : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P) (A : QuadraticMap R M₁ P) :
    ((QuadraticMap.pi Q).prod A).Equivalent
      ((Q 0).prod ((QuadraticMap.pi fun i : Fin n ↦ Q i.succ).prod A)) :=
  ⟨((IsometryEquiv.consPi Q).symm.prod (IsometryEquiv.refl A)).trans
    (IsometryEquiv.prodAssoc _ _ _)⟩

/-- An empty orthogonal sum indexed by `Fin 0` may be deleted from an orthogonal product. -/
theorem equivalent_pi_zero_prod {M : Fin 0 → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P) (A : QuadraticMap R M₁ P) :
    ((QuadraticMap.pi Q).prod A).Equivalent A :=
  ⟨IsometryEquiv.uniqueProd _ A⟩

/-- The orthogonal sum of isometric equivalences acts coordinatewise. -/
@[simp]
theorem IsometryEquiv.pi_apply {ι : Type*} [Fintype ι] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) (x : ∀ i, M i) (i : ι) :
    IsometryEquiv.pi e x i = e i (x i) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, IsometryEquiv.pi_toLinearEquiv,
    LinearEquiv.piCongrRight_apply, IsometryEquiv.coe_toLinearEquiv]

/-- `LinearEquiv.piCongrLeft` is isometric: reindexing an orthogonal sum along an equivalence of
its finite index types does not change it. -/
def IsometryEquiv.piCongrLeft {ι ι' : Type*} [Fintype ι] [Fintype ι'] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P)
    (e : ι' ≃ ι) :
    (QuadraticMap.pi fun i' ↦ Q (e i')).IsometryEquiv (QuadraticMap.pi Q) where
  toLinearEquiv := LinearEquiv.piCongrLeft R M e
  map_app' x := by
    rw [QuadraticMap.pi_apply, QuadraticMap.pi_apply]
    exact (Fintype.sum_equiv e (fun i' ↦ Q (e i') (x i')) _ fun i' ↦
      congrArg (Q (e i')) (Equiv.piCongrLeft_apply_apply M e x i').symm).symm

/-- Reindexing an orthogonal sum has `LinearEquiv.piCongrLeft` as its underlying linear map. -/
@[simp]
theorem IsometryEquiv.toLinearEquiv_piCongrLeft {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (Q : ∀ i, QuadraticMap R (M i) P) (e : ι' ≃ ι) :
    (IsometryEquiv.piCongrLeft Q e).toLinearEquiv = LinearEquiv.piCongrLeft R M e :=
  (rfl)

/-- The forward map of `QuadraticMap.IsometryEquiv.piCongrLeft` at a reindexed coordinate. -/
@[simp]
theorem IsometryEquiv.piCongrLeft_apply_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (Q : ∀ i, QuadraticMap R (M i) P) (e : ι' ≃ ι) (x : ∀ i', M (e i')) (i' : ι') :
    IsometryEquiv.piCongrLeft Q e x (e i') = x i' :=
  Equiv.piCongrLeft_apply_apply M e x i'

/-- The inverse map of `QuadraticMap.IsometryEquiv.piCongrLeft` reads a reindexed coordinate. -/
@[simp]
theorem IsometryEquiv.piCongrLeft_symm_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (Q : ∀ i, QuadraticMap R (M i) P) (e : ι' ≃ ι) (y : ∀ i, M i) (i' : ι') :
    (IsometryEquiv.piCongrLeft Q e).symm y i' = y (e i') := by
  conv_rhs => rw [← (IsometryEquiv.piCongrLeft Q e).apply_symm_apply y]
  exact (IsometryEquiv.piCongrLeft_apply_apply Q e _ i').symm

/-- Restriction to the summands indexed by `{i // S i}` is isometric when every other summand is
carried by a trivial module: such summands may be deleted from an orthogonal sum. -/
def IsometryEquiv.piSubtype {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P) (S : ι → Prop) [DecidablePred S]
    (hS : ∀ i, ¬S i → Subsingleton (M i)) :
    (QuadraticMap.pi Q).IsometryEquiv (QuadraticMap.pi fun i : Subtype S ↦ Q i) where
  toFun x i := x i
  invFun y i := if hi : S i then y ⟨i, hi⟩ else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun i ↦ by
    by_cases hi : S i
    · simp [hi]
    · have := hS i hi
      exact Subsingleton.elim _ _
  right_inv y := funext fun i ↦ by simp [i.property]
  map_app' x := by
    have hzero : ∑ i : {i // ¬S i}, Q i (x i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have := hS i i.property
      rw [Subsingleton.elim (x i) 0, map_zero]
    rw [QuadraticMap.pi_apply, QuadraticMap.pi_apply,
      ← Fintype.sum_subtype_add_sum_subtype S, hzero, add_zero]

/-- The forward map of `QuadraticMap.IsometryEquiv.piSubtype` restricts to the retained summands. -/
@[simp]
theorem IsometryEquiv.piSubtype_apply {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P)
    (S : ι → Prop) [DecidablePred S] (hS : ∀ i, ¬S i → Subsingleton (M i)) (x : ∀ i, M i)
    (i : Subtype S) :
    IsometryEquiv.piSubtype Q S hS x i = x i :=
  (rfl)

/-- The inverse map of `QuadraticMap.IsometryEquiv.piSubtype` extends by zero. -/
@[simp]
theorem IsometryEquiv.piSubtype_symm_apply {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P)
    (S : ι → Prop) [DecidablePred S] (hS : ∀ i, ¬S i → Subsingleton (M i))
    (y : ∀ i : Subtype S, M i) (i : ι) :
    (IsometryEquiv.piSubtype Q S hS).symm y i = if hi : S i then y ⟨i, hi⟩ else 0 :=
  (rfl)

section OrthogonalDecomposition

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An orthogonal direct-sum decomposition of a quadratic space, orthogonal for the polar form,
gives an isometry from the product of the two restricted forms to the original form. -/
noncomputable def IsometryEquiv.prodRestrictOrthogonal (Q : QuadraticForm R V)
    (W : Submodule R V) (hW : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W)) :
    ((Q.restrict W).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W))).IsometryEquiv Q where
  toLinearEquiv := W.prodEquivOfIsCompl (LinearMap.BilinForm.orthogonal Q.polarBilin W) hW
  map_app' x := by
    -- Expose the complementary-subspace equivalence as addition of the two components.
    change Q ((x.1 : V) + x.2) = Q x.1 + Q x.2
    rw [QuadraticMap.map_add Q, (isOrtho_polarBilin.mp
        (x.2.property x.1 x.1.property)).polar_eq_zero,
      add_zero]

/-- The orthogonal-decomposition isometry sends a pair to the sum of its components. -/
@[simp]
theorem IsometryEquiv.prodRestrictOrthogonal_apply (Q : QuadraticForm R V)
    (W : Submodule R V) (hW : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W))
    (x : W × LinearMap.BilinForm.orthogonal Q.polarBilin W) :
    IsometryEquiv.prodRestrictOrthogonal Q W hW x = (x.1 : V) + x.2 :=
  Submodule.coe_prodEquivOfIsCompl' W _ hW x

/-- The inverse of the orthogonal-decomposition isometry sends a vector to its two projections
along the decomposition. -/
@[simp]
theorem IsometryEquiv.prodRestrictOrthogonal_symm_apply (Q : QuadraticForm R V)
    (W : Submodule R V) (hW : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W))
    (v : V) :
    (IsometryEquiv.prodRestrictOrthogonal Q W hW).symm v =
      (W.projectionOnto _ hW v, (LinearMap.BilinForm.orthogonal Q.polarBilin W).projectionOnto W
        hW.symm v) :=
  Submodule.prodEquivOfIsCompl_symm_apply hW v

end OrthogonalDecomposition

end QuadraticMap

open QuadraticMap

namespace QuadraticMap

open TauCeti.QuadraticMap

section OrthogonalGroup

variable {R M₁ M₂ N : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N]
  (Q₁ : QuadraticMap R M₁ N) (Q₂ : QuadraticMap R M₂ N)

variable {Q₁ Q₂} in
/-- The componentwise product of orthogonal transformations of `Q₁` and `Q₂` is an orthogonal
transformation of their orthogonal sum `Q₁.prod Q₂`. -/
theorem prodCongr_mem_orthogonalGroup {f₁ : M₁ ≃ₗ[R] M₁} {f₂ : M₂ ≃ₗ[R] M₂}
    (hf₁ : f₁ ∈ orthogonalGroup Q₁) (hf₂ : f₂ ∈ orthogonalGroup Q₂) :
    f₁.prodCongr f₂ ∈ orthogonalGroup (Q₁.prod Q₂) := mem_orthogonalGroup_iff.mpr fun x ↦ by
  simp [map_app_of_mem_orthogonalGroup hf₁, map_app_of_mem_orthogonalGroup hf₂]

/-- The orthogonal sum of orthogonal transformations: a pair `(f₁, f₂)` of orthogonal
transformations of `Q₁` and `Q₂` acts on `M₁ × M₂` componentwise, preserving `Q₁.prod Q₂`.

It is injective (`orthogonalGroupProd_injective`), and its image is exactly the subgroup of
orthogonal transformations of `Q₁.prod Q₂` that preserve both summands
(`mem_range_orthogonalGroupProd_iff`). -/
def orthogonalGroupProd :
    orthogonalGroup Q₁ × orthogonalGroup Q₂ →* orthogonalGroup (Q₁.prod Q₂) where
  toFun f := ⟨(f.1 : M₁ ≃ₗ[R] M₁).prodCongr (f.2 : M₂ ≃ₗ[R] M₂),
    prodCongr_mem_orthogonalGroup f.1.property f.2.property⟩
  map_one' := by ext x <;> simp
  map_mul' f g := by ext x <;> simp

/-- The orthogonal sum of two orthogonal transformations acts componentwise. -/
@[simp]
theorem orthogonalGroupProd_apply (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) (x : M₁ × M₂) :
    (orthogonalGroupProd Q₁ Q₂ f : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) x =
      ((f.1 : M₁ ≃ₗ[R] M₁) x.1, (f.2 : M₂ ≃ₗ[R] M₂) x.2) :=
  (rfl)

/-- The orthogonal transformation `orthogonalGroupProd Q₁ Q₂ f` is the product of the two
underlying linear automorphisms. -/
theorem coe_orthogonalGroupProd (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) :
    (orthogonalGroupProd Q₁ Q₂ f : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) =
      (f.1 : M₁ ≃ₗ[R] M₁).prodCongr (f.2 : M₂ ≃ₗ[R] M₂) :=
  (rfl)

/-- The orthogonal sum of orthogonal groups embeds into the orthogonal group of the orthogonal
sum. -/
theorem orthogonalGroupProd_injective : Function.Injective (orthogonalGroupProd Q₁ Q₂) :=
  fun f g h ↦ by
    have := congrArg Subtype.val h
    rw [coe_orthogonalGroupProd, coe_orthogonalGroupProd, LinearEquiv.prodCongr_inj] at this
    exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

/-- **The image of the orthogonal sum of orthogonal groups.** An orthogonal transformation `g` of
`Q₁.prod Q₂` is an orthogonal sum `f₁ ⊕ f₂` of orthogonal transformations of `Q₁` and `Q₂`
exactly when it preserves both summands, that is, maps `M₁ × 0` into `M₁ × 0` and `0 × M₂` into
`0 × M₂`. -/
theorem mem_range_orthogonalGroupProd_iff {g : orthogonalGroup (Q₁.prod Q₂)} :
    g ∈ (orthogonalGroupProd Q₁ Q₂).range ↔
      (∀ m₁, ((g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) (m₁, 0)).2 = 0) ∧
        ∀ m₂, ((g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) (0, m₂)).1 = 0 := by
  rw [← LinearEquiv.exists_prodCongr_eq_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.1, f.2, by rw [← hf, coe_orthogonalGroupProd]⟩, ?_⟩
  rintro ⟨e₁, e₂, he⟩
  -- The two factors are orthogonal because `g` is, evaluated on each summand.
  have he₁ : e₁ ∈ orthogonalGroup Q₁ := mem_orthogonalGroup_iff.mpr fun m ↦ by
    simpa [← he] using map_app_of_mem_orthogonalGroup g.property (m, 0)
  have he₂ : e₂ ∈ orthogonalGroup Q₂ := mem_orthogonalGroup_iff.mpr fun m ↦ by
    simpa [← he] using map_app_of_mem_orthogonalGroup g.property (0, m)
  exact ⟨(⟨e₁, he₁⟩, ⟨e₂, he₂⟩), Subtype.ext he⟩

/-- `orthogonalGroupProd` is natural with respect to products of isometric equivalences. -/
@[simp]
theorem orthogonalGroupCongr_prod_orthogonalGroupProd
    {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂']
    {Q₁' : QuadraticMap R M₁' N} {Q₂' : QuadraticMap R M₂' N}
    (e₁ : Q₁.IsometryEquiv Q₁') (e₂ : Q₂.IsometryEquiv Q₂')
    (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) :
    (e₁.prod e₂).orthogonalGroupCongr (orthogonalGroupProd Q₁ Q₂ f) =
      orthogonalGroupProd Q₁' Q₂' (e₁.orthogonalGroupCongr f.1, e₂.orthogonalGroupCongr f.2) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (e₁.prod e₂).toLinearEquiv.surjective m
  have h : (e₁.prod e₂).symm (e₁ x₁, e₂ x₂) = (x₁, x₂) := by
    have := (e₁.prod e₂).symm_apply_apply (x₁, x₂)
    rwa [IsometryEquiv.prod_apply] at this
  simp [h]

/-- Deleting a trivial left summand along `IsometryEquiv.uniqueProd` sends an orthogonal sum of
orthogonal transformations to its second factor. -/
@[simp]
theorem orthogonalGroupCongr_uniqueProd_orthogonalGroupProd [Unique M₁]
    (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) :
    (IsometryEquiv.uniqueProd Q₁ Q₂).orthogonalGroupCongr (orthogonalGroupProd Q₁ Q₂ f) = f.2 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  obtain ⟨x, rfl⟩ := (IsometryEquiv.uniqueProd Q₁ Q₂).toLinearEquiv.surjective m
  simp

/-- Deleting a trivial right summand along `IsometryEquiv.prodUnique` sends an orthogonal sum of
orthogonal transformations to its first factor. -/
@[simp]
theorem orthogonalGroupCongr_prodUnique_orthogonalGroupProd [Unique M₂]
    (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) :
    (IsometryEquiv.prodUnique Q₁ Q₂).orthogonalGroupCongr (orthogonalGroupProd Q₁ Q₂ f) = f.1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  obtain ⟨x, rfl⟩ := (IsometryEquiv.prodUnique Q₁ Q₂).toLinearEquiv.surjective m
  simp

/-- `orthogonalGroupProd` is associative up to transport along `IsometryEquiv.prodAssoc`. -/
@[simp]
theorem orthogonalGroupCongr_prodAssoc_orthogonalGroupProd
    {M₃ : Type*} [AddCommMonoid M₃] [Module R M₃] (Q₃ : QuadraticMap R M₃ N)
    (f₁ : orthogonalGroup Q₁) (f₂ : orthogonalGroup Q₂) (f₃ : orthogonalGroup Q₃) :
    (IsometryEquiv.prodAssoc Q₁ Q₂ Q₃).orthogonalGroupCongr
        (orthogonalGroupProd (Q₁.prod Q₂) Q₃ (orthogonalGroupProd Q₁ Q₂ (f₁, f₂), f₃)) =
      orthogonalGroupProd Q₁ (Q₂.prod Q₃) (f₁, orthogonalGroupProd Q₂ Q₃ (f₂, f₃)) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  obtain ⟨x, rfl⟩ := (IsometryEquiv.prodAssoc Q₁ Q₂ Q₃).toLinearEquiv.surjective m
  simp

/-- Swapping the two summands along `IsometryEquiv.prodComm` swaps the two factors of
`orthogonalGroupProd`. -/
@[simp]
theorem orthogonalGroupCongr_prodComm_orthogonalGroupProd
    (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) :
    (IsometryEquiv.prodComm Q₁ Q₂).orthogonalGroupCongr (orthogonalGroupProd Q₁ Q₂ f) =
      orthogonalGroupProd Q₂ Q₁ f.swap := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  obtain ⟨x, rfl⟩ := (IsometryEquiv.prodComm Q₁ Q₂).toLinearEquiv.surjective m
  have h : (IsometryEquiv.prodComm Q₁ Q₂).symm x.swap = x :=
    (IsometryEquiv.prodComm Q₁ Q₂).symm_apply_apply x
  simp [h]

end OrthogonalGroup

section SpecialOrthogonalGroup

variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommMonoid N] [Module R N]
  (Q₁ : QuadraticMap R M₁ N) (Q₂ : QuadraticMap R M₂ N)
  [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

/-- The determinant of an orthogonal sum of orthogonal transformations is the product of their
determinants. -/
@[simp]
theorem det_orthogonalGroupProd (f : orthogonalGroup Q₁ × orthogonalGroup Q₂) :
    LinearEquiv.det (orthogonalGroupProd Q₁ Q₂ f : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) =
      LinearEquiv.det (f.1 : M₁ ≃ₗ[R] M₁) * LinearEquiv.det (f.2 : M₂ ≃ₗ[R] M₂) := by
  rw [coe_orthogonalGroupProd, LinearEquiv.det_prodCongr]

/-- Combine special orthogonal transformations of two finite free quadratic maps with a common
codomain into a special orthogonal transformation of their product. -/
def specialOrthogonalGroupProd :
    specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂ →*
      specialOrthogonalGroup (Q₁.prod Q₂) where
  toFun f := ⟨(f.1 : M₁ ≃ₗ[R] M₁).prodCongr (f.2 : M₂ ≃ₗ[R] M₂),
    mem_specialOrthogonalGroup_iff.mpr
      ⟨prodCongr_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q₁ f.1.property)
        (specialOrthogonalGroup_le_orthogonalGroup Q₂ f.2.property), by
        rw [LinearEquiv.det_prodCongr, det_coe_specialOrthogonalGroup,
          det_coe_specialOrthogonalGroup, mul_one]⟩⟩
  map_one' := by ext x <;> simp
  map_mul' f g := by ext x <;> simp

/-- The special orthogonal transformation `specialOrthogonalGroupProd Q₁ Q₂ f` is the product of
the two underlying linear automorphisms. -/
theorem coe_specialOrthogonalGroupProd (f : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) :
    (specialOrthogonalGroupProd Q₁ Q₂ f : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) =
      (f.1 : M₁ ≃ₗ[R] M₁).prodCongr (f.2 : M₂ ≃ₗ[R] M₂) :=
  (rfl)

/-- The product of two special orthogonal transformations acts componentwise. -/
@[simp]
theorem specialOrthogonalGroupProd_apply
    (fg : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) (x : M₁ × M₂) :
    ((specialOrthogonalGroupProd Q₁ Q₂ fg : specialOrthogonalGroup _) :
      (M₁ × M₂) ≃ₗ[R] (M₁ × M₂)) x =
      ((fg.1 : M₁ ≃ₗ[R] M₁) x.1, (fg.2 : M₂ ≃ₗ[R] M₂) x.2) :=
  (rfl)

/-- Forgetting determinant one commutes with forming orthogonal sums of special orthogonal
transformations. -/
@[simp]
theorem specialOrthogonalToOrthogonal_specialOrthogonalGroupProd
    (f : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) :
    specialOrthogonalToOrthogonal (Q₁.prod Q₂) (specialOrthogonalGroupProd Q₁ Q₂ f) =
      orthogonalGroupProd Q₁ Q₂
        (specialOrthogonalToOrthogonal Q₁ f.1, specialOrthogonalToOrthogonal Q₂ f.2) := by
  apply Subtype.ext
  rw [coe_specialOrthogonalToOrthogonal, coe_orthogonalGroupProd, coe_specialOrthogonalGroupProd,
    coe_specialOrthogonalToOrthogonal, coe_specialOrthogonalToOrthogonal]

/-- The orthogonal sum of special orthogonal groups embeds into the special orthogonal group of
the orthogonal sum. -/
theorem specialOrthogonalGroupProd_injective :
    Function.Injective (specialOrthogonalGroupProd Q₁ Q₂) := fun f g h ↦ by
  have := congrArg Subtype.val h
  rw [coe_specialOrthogonalGroupProd, coe_specialOrthogonalGroupProd,
    LinearEquiv.prodCongr_inj] at this
  exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

/-- Embed `SO(Q₁)` into `SO(Q₁.prod Q₂)` by extending with the identity on the second summand. -/
noncomputable def specialOrthogonalGroupProdInl :
    specialOrthogonalGroup Q₁ →* specialOrthogonalGroup (Q₁.prod Q₂) :=
  (specialOrthogonalGroupProd Q₁ Q₂).comp (MonoidHom.inl (specialOrthogonalGroup Q₁) _)

/-- Extending a special orthogonal transformation by the identity on the second summand acts
componentwise. -/
@[simp]
theorem specialOrthogonalGroupProdInl_apply
    (f : specialOrthogonalGroup Q₁) (x : M₁ × M₂) :
    ((specialOrthogonalGroupProdInl Q₁ Q₂ f : specialOrthogonalGroup _) :
      (M₁ × M₂) ≃ₗ[R] (M₁ × M₂)) x = ((f : M₁ ≃ₗ[R] M₁) x.1, x.2) := by
  rw [specialOrthogonalGroupProdInl, MonoidHom.comp_apply, MonoidHom.inl_apply,
    specialOrthogonalGroupProd_apply]
  rfl

/-- Embedding `SO(Q₁)` into `SO(Q₁.prod Q₂)` via the identity on the second summand is
injective. -/
theorem specialOrthogonalGroupProdInl_injective :
    Function.Injective (specialOrthogonalGroupProdInl Q₁ Q₂) :=
  (specialOrthogonalGroupProd_injective Q₁ Q₂).comp
    (Function.HasLeftInverse.injective ⟨Prod.fst, fun _ ↦ rfl⟩)

/-- **The image of the orthogonal sum of special orthogonal groups.** A special orthogonal
transformation `g` of `Q₁.prod Q₂` is an orthogonal sum `f₁ ⊕ f₂` of special orthogonal
transformations of `Q₁` and `Q₂` exactly when it preserves both summands and both of its diagonal
blocks `M₁ → M₁` and `M₂ → M₂` have determinant one. Preserving the summands alone does not
suffice, since `f₁ ⊕ f₂` with `det f₁ = det f₂ = -1` is special orthogonal. -/
theorem mem_range_specialOrthogonalGroupProd_iff {g : specialOrthogonalGroup (Q₁.prod Q₂)} :
    g ∈ (specialOrthogonalGroupProd Q₁ Q₂).range ↔
      (∀ m₁, ((g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) (m₁, 0)).2 = 0) ∧
        (∀ m₂, ((g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) (0, m₂)).1 = 0) ∧
        LinearMap.det (LinearMap.fst R M₁ M₂ ∘ₗ (g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂).toLinearMap ∘ₗ
          LinearMap.inl R M₁ M₂) = 1 ∧
        LinearMap.det (LinearMap.snd R M₁ M₂ ∘ₗ (g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂).toLinearMap ∘ₗ
          LinearMap.inr R M₁ M₂) = 1 := by
  -- The two diagonal blocks of an orthogonal sum `f₁ ⊕ f₂` are `f₁` and `f₂`.
  have key (f₁ : M₁ ≃ₗ[R] M₁) (f₂ : M₂ ≃ₗ[R] M₂) :
      LinearMap.fst R M₁ M₂ ∘ₗ (f₁.prodCongr f₂).toLinearMap ∘ₗ LinearMap.inl R M₁ M₂ =
          f₁.toLinearMap ∧
        LinearMap.snd R M₁ M₂ ∘ₗ (f₁.prodCongr f₂).toLinearMap ∘ₗ LinearMap.inr R M₁ M₂ =
          f₂.toLinearMap :=
    ⟨by ext; simp, by ext; simp⟩
  constructor
  · rintro ⟨f, rfl⟩
    rw [coe_specialOrthogonalGroupProd, (key _ _).1, (key _ _).2, ← LinearEquiv.coe_det,
      ← LinearEquiv.coe_det, det_coe_specialOrthogonalGroup, det_coe_specialOrthogonalGroup]
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, rfl, rfl⟩
  rintro ⟨h₁, h₂, d₁, d₂⟩
  obtain ⟨f, hf⟩ := (mem_range_orthogonalGroupProd_iff Q₁ Q₂
    (g := ⟨g, specialOrthogonalGroup_le_orthogonalGroup _ g.property⟩)).mpr ⟨h₁, h₂⟩
  have hg := congrArg Subtype.val hf
  rw [coe_orthogonalGroupProd] at hg
  rw [← hg, (key _ _).1, ← LinearEquiv.coe_det, Units.val_eq_one] at d₁
  rw [← hg, (key _ _).2, ← LinearEquiv.coe_det, Units.val_eq_one] at d₂
  exact ⟨(⟨f.1, mem_specialOrthogonalGroup_iff.mpr ⟨f.1.property, d₁⟩⟩,
    ⟨f.2, mem_specialOrthogonalGroup_iff.mpr ⟨f.2.property, d₂⟩⟩), Subtype.ext hg⟩

/-- A special orthogonal transformation of `Q₁.prod Q₂` that maps the first summand into itself
and fixes the second summand pointwise is the orthogonal sum `(g₁, 1)` for some
`g₁ ∈ SO(Q₁)`. -/
theorem exists_specialOrthogonalGroupProd_one_of_preserves_inl_of_fixes_inr
    (h' : specialOrthogonalGroup (Q₁.prod Q₂))
    (hinvariant :
      ∀ m₁ : M₁, ((h' : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) (m₁, 0)).2 = 0)
    (hfix : ∀ m₂ : M₂,
      (h' : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) (0, m₂) = (0, m₂)) :
    ∃ g₁ : specialOrthogonalGroup Q₁, specialOrthogonalGroupProd Q₁ Q₂ (g₁, 1) = h' := by
  have hmemO :
      (⟨h', specialOrthogonalGroup_le_orthogonalGroup _ h'.property⟩ :
          orthogonalGroup (Q₁.prod Q₂)) ∈
        (orthogonalGroupProd Q₁ Q₂).range :=
    (mem_range_orthogonalGroupProd_iff Q₁ Q₂).mpr
      ⟨hinvariant, fun m₂ ↦ by simp [hfix m₂]⟩
  obtain ⟨⟨f₁, f₂⟩, hf⟩ := hmemO
  have hcoe : (h' : (M₁ × M₂) ≃ₗ[R] M₁ × M₂) =
      (f₁ : M₁ ≃ₗ[R] M₁).prodCongr (f₂ : M₂ ≃ₗ[R] M₂) := by
    have hval := (congrArg Subtype.val hf).symm
    rwa [coe_orthogonalGroupProd] at hval
  have hf₂ : (f₂ : M₂ ≃ₗ[R] M₂) = LinearEquiv.refl R M₂ := by
    ext m₂
    have hm₂ := congrArg
      (fun φ : (M₁ × M₂) ≃ₗ[R] M₁ × M₂ ↦ (φ (0, m₂)).2) hcoe
    simpa [hfix m₂] using hm₂.symm
  have hdet : LinearEquiv.det (f₁ : M₁ ≃ₗ[R] M₁) = 1 := by
    have hdet' := det_coe_specialOrthogonalGroup h'
    rw [hcoe, LinearEquiv.det_prodCongr, hf₂, LinearEquiv.det_refl, mul_one] at hdet'
    exact hdet'
  refine ⟨⟨f₁, mem_specialOrthogonalGroup_iff.mpr ⟨f₁.property, hdet⟩⟩, Subtype.ext ?_⟩
  rw [coe_specialOrthogonalGroupProd, hcoe, hf₂]
  rfl

/-- `specialOrthogonalGroupProd` is natural with respect to products of isometric equivalences. -/
@[simp]
theorem specialOrthogonalGroupCongr_prod_specialOrthogonalGroupProd
    {M₁' M₂' : Type*} [AddCommGroup M₁'] [Module R M₁'] [Module.Free R M₁'] [Module.Finite R M₁']
    [AddCommGroup M₂'] [Module R M₂'] [Module.Free R M₂'] [Module.Finite R M₂']
    {Q₁' : QuadraticMap R M₁' N} {Q₂' : QuadraticMap R M₂' N}
    (e₁ : Q₁.IsometryEquiv Q₁') (e₂ : Q₂.IsometryEquiv Q₂')
    (f : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) :
    (e₁.prod e₂).specialOrthogonalGroupCongr (specialOrthogonalGroupProd Q₁ Q₂ f) =
      specialOrthogonalGroupProd Q₁' Q₂'
        (e₁.specialOrthogonalGroupCongr f.1, e₂.specialOrthogonalGroupCongr f.2) :=
  specialOrthogonalToOrthogonal_injective (by simp)

/-- Deleting a trivial left summand along `IsometryEquiv.uniqueProd` sends an orthogonal sum of
special orthogonal transformations to its second factor. -/
@[simp]
theorem specialOrthogonalGroupCongr_uniqueProd_specialOrthogonalGroupProd [Unique M₁]
    (f : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) :
    (IsometryEquiv.uniqueProd Q₁ Q₂).specialOrthogonalGroupCongr
        (specialOrthogonalGroupProd Q₁ Q₂ f) =
      f.2 :=
  specialOrthogonalToOrthogonal_injective (by simp)

/-- Deleting a trivial right summand along `IsometryEquiv.prodUnique` sends an orthogonal sum of
special orthogonal transformations to its first factor. -/
@[simp]
theorem specialOrthogonalGroupCongr_prodUnique_specialOrthogonalGroupProd [Unique M₂]
    (f : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) :
    (IsometryEquiv.prodUnique Q₁ Q₂).specialOrthogonalGroupCongr
        (specialOrthogonalGroupProd Q₁ Q₂ f) =
      f.1 :=
  specialOrthogonalToOrthogonal_injective (by simp)

/-- `specialOrthogonalGroupProd` is associative up to transport along
`IsometryEquiv.prodAssoc`. -/
@[simp]
theorem specialOrthogonalGroupCongr_prodAssoc_specialOrthogonalGroupProd
    {M₃ : Type*} [AddCommGroup M₃] [Module R M₃] [Module.Free R M₃] [Module.Finite R M₃]
    (Q₃ : QuadraticMap R M₃ N)
    (f₁ : specialOrthogonalGroup Q₁) (f₂ : specialOrthogonalGroup Q₂)
    (f₃ : specialOrthogonalGroup Q₃) :
    (IsometryEquiv.prodAssoc Q₁ Q₂ Q₃).specialOrthogonalGroupCongr
        (specialOrthogonalGroupProd (Q₁.prod Q₂) Q₃
          (specialOrthogonalGroupProd Q₁ Q₂ (f₁, f₂), f₃)) =
      specialOrthogonalGroupProd Q₁ (Q₂.prod Q₃)
        (f₁, specialOrthogonalGroupProd Q₂ Q₃ (f₂, f₃)) :=
  specialOrthogonalToOrthogonal_injective (by simp)

/-- Swapping the two summands along `IsometryEquiv.prodComm` swaps the two factors of
`specialOrthogonalGroupProd`. -/
@[simp]
theorem specialOrthogonalGroupCongr_prodComm_specialOrthogonalGroupProd
    (f : specialOrthogonalGroup Q₁ × specialOrthogonalGroup Q₂) :
    (IsometryEquiv.prodComm Q₁ Q₂).specialOrthogonalGroupCongr
        (specialOrthogonalGroupProd Q₁ Q₂ f) =
      specialOrthogonalGroupProd Q₂ Q₁ f.swap :=
  specialOrthogonalToOrthogonal_injective (by simp)

end SpecialOrthogonalGroup

section Reflection

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)

/-- The reflection of `Q₁.prod Q₂` in a vector `(v, 0)` of the first summand is the orthogonal sum
of the reflection of `Q₁` in `v` with the identity of the second summand. -/
theorem orthogonalGroupProd_reflectionOrthogonal_one (v : M₁) [Invertible (Q₁ v)] :
    letI : Invertible ((Q₁.prod Q₂) (v, 0)) :=
      (‹Invertible (Q₁ v)›).copy _ (by simp)
    orthogonalGroupProd Q₁ Q₂ (reflectionOrthogonal Q₁ v, 1) =
      reflectionOrthogonal (Q₁.prod Q₂) (v, 0) := by
  let : Invertible ((Q₁.prod Q₂) (v, 0)) :=
    (‹Invertible (Q₁ v)›).copy _ (by simp)
  ext x <;> simp [reflection_apply]

/-- The reflection of `Q₁.prod Q₂` in a vector `(0, w)` of the second summand is the orthogonal sum
of the identity of the first summand with the reflection of `Q₂` in `w`. -/
theorem orthogonalGroupProd_one_reflectionOrthogonal (w : M₂) [Invertible (Q₂ w)] :
    letI : Invertible ((Q₁.prod Q₂) (0, w)) :=
      (‹Invertible (Q₂ w)›).copy _ (by simp)
    orthogonalGroupProd Q₁ Q₂ (1, reflectionOrthogonal Q₂ w) =
      reflectionOrthogonal (Q₁.prod Q₂) (0, w) := by
  let : Invertible ((Q₁.prod Q₂) (0, w)) :=
    (‹Invertible (Q₂ w)›).copy _ (by simp)
  ext x <;> simp [reflection_apply]

end Reflection

section Orthogonal

variable {R M₁ M₂ N : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}

/-- Concatenating a `Q₁`-orthogonal family of `M₁` and a `Q₂`-orthogonal family of `M₂`, placed in
the two summands, gives a family orthogonal for the orthogonal sum `Q₁.prod Q₂`. -/
theorem isOrthoᵢ_associated_prod {ι₁ ι₂ : Type*} {v₁ : ι₁ → M₁} {v₂ : ι₂ → M₂}
    (h₁ : (associated Q₁).IsOrthoᵢ v₁) (h₂ : (associated Q₂).IsOrthoᵢ v₂) :
    (associated (Q₁.prod Q₂)).IsOrthoᵢ (Sum.elim (fun i ↦ (v₁ i, 0)) fun j ↦ (0, v₂ j)) := by
  rw [LinearMap.isOrthoᵢ_def] at h₁ h₂ ⊢
  rintro (i | i) (j | j) hij
  · simpa using h₁ i j (Sum.inl.inj_iff.not.1 hij)
  · simp
  · simp
  · simpa using h₂ i j (Sum.inr.inj_iff.not.1 hij)

end Orthogonal

section PolarNondegenerate

variable {R M₁ M₂ P : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup P] [Module R P]

/-- Polarization of `QuadraticMap.pi Q` with a `Pi.single` vector on the left picks out the
`i`-th summand. -/
theorem polar_pi_single_left {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P)
    (i : ι) (x : M i) (y : ∀ i, M i) :
    polar (QuadraticMap.pi Q) (Pi.single i x) y = polar (Q i) x (y i) := by
  rw [QuadraticMap.Ring.polar_pi, Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Polarization of `QuadraticMap.pi Q` with a `Pi.single` vector on the right picks out the
`i`-th summand. -/
theorem polar_pi_single_right {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (Q : ∀ i, QuadraticMap R (M i) P)
    (i : ι) (x : ∀ i, M i) (y : M i) :
    polar (QuadraticMap.pi Q) x (Pi.single i y) = polar (Q i) (x i) y := by
  rw [polar_comm, polar_pi_single_left, polar_comm]

/-- The polar bilinear map of an orthogonal product is nondegenerate if and only if both factors
have nondegenerate polar bilinear maps. -/
theorem nondegenerate_polarBilin_prod_iff
    {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P} :
    (Q₁.prod Q₂).polarBilin.Nondegenerate ↔
      Q₁.polarBilin.Nondegenerate ∧ Q₂.polarBilin.Nondegenerate := by
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft (Q₁.prod Q₂).isRefl_polarBilin,
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft Q₁.isRefl_polarBilin,
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft Q₂.isRefl_polarBilin]
  refine ⟨fun h ↦ ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ p hp ↦ ?_⟩
  · have h0 := h (x₁, 0) fun q ↦ by
      simpa [polarBilin_apply_apply] using hx₁ q.1
    exact congrArg Prod.fst h0
  · have h0 := h (0, x₂) fun q ↦ by
      simpa [polarBilin_apply_apply] using hx₂ q.2
    exact congrArg Prod.snd h0
  · refine Prod.ext (h₁ p.1 fun y₁ ↦ ?_) (h₂ p.2 fun y₂ ↦ ?_)
    · simpa [polarBilin_apply_apply] using hp (y₁, 0)
    · simpa [polarBilin_apply_apply] using hp (0, y₂)

/-- The polar bilinear map of a finite orthogonal sum is nondegenerate if and only if every
summand has nondegenerate polar bilinear map. -/
theorem nondegenerate_polarBilin_pi_iff {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {Q : ∀ i, QuadraticMap R (M i) P} :
    (QuadraticMap.pi Q).polarBilin.Nondegenerate ↔
      ∀ i, (Q i).polarBilin.Nondegenerate := by
  classical
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft (QuadraticMap.pi Q).isRefl_polarBilin]
  simp_rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft (Q _).isRefl_polarBilin]
  refine ⟨fun h i x hx ↦ ?_, fun h x hx ↦ funext fun i ↦ h i (x i) fun y ↦ ?_⟩
  · have h0 := h (Pi.single i x) fun y ↦ by
      rw [polarBilin_apply_apply, polar_pi_single_left, ← polarBilin_apply_apply]
      exact hx (y i)
    simpa using congrFun h0 i
  · rw [polarBilin_apply_apply, ← polar_pi_single_right, ← polarBilin_apply_apply]
    exact hx (Pi.single i y)

end PolarNondegenerate

section OrthogonalRangeInl

variable {R M₁ M₂ P : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P]

/-- The linear map underlying `QuadraticMap.Isometry.inr Q₁ Q₂` is `LinearMap.inr`. -/
@[simp]
theorem Isometry.toLinearMap_inr (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    (Isometry.inr Q₁ Q₂).toLinearMap = LinearMap.inr R M₁ M₂ :=
  LinearMap.ext fun m₂ ↦ by rw [Isometry.coe_toLinearMap, Isometry.inr_apply, LinearMap.inr_apply]

end OrthogonalRangeInl

section OrthogonalRangeInlForm

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- When `Q₁` has nondegenerate polar bilinear form, the polar orthogonal complement of the first
summand `range (Isometry.inl Q₁ Q₂)` in `Q₁.prod Q₂` is the second summand
`range (Isometry.inr Q₁ Q₂)`. -/
theorem orthogonal_polarBilin_range_inl
    (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) (hQ₁ : Q₁.polarBilin.Nondegenerate) :
    LinearMap.BilinForm.orthogonal (Q₁.prod Q₂).polarBilin
        (LinearMap.range (Isometry.inl Q₁ Q₂).toLinearMap) =
      LinearMap.range (Isometry.inr Q₁ Q₂).toLinearMap := by
  rw [Isometry.toLinearMap_inr, LinearMap.range_inr]
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range, Isometry.coe_toLinearMap,
    Isometry.inl_apply, polarBilin_apply_apply, forall_exists_index, forall_apply_eq_imp_iff,
    QuadraticMap.polar_prod, polar_zero_left, add_zero, LinearMap.mem_ker, LinearMap.fst_apply]
  exact ⟨fun hx ↦ hQ₁.2 x.1 fun y ↦ by simpa [polarBilin_apply_apply] using hx y,
    fun hx w ↦ by simp [hx]⟩

/-- When `Q₁` has nondegenerate polar bilinear form, the restriction of `Q₁.prod Q₂` to the polar
orthogonal complement of the first summand `range (Isometry.inl Q₁ Q₂)` is isometric to `Q₂`. -/
noncomputable def orthogonalRangeInlEquiv
    (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) (hQ₁ : Q₁.polarBilin.Nondegenerate) :
    ((Q₁.prod Q₂).restrict
      (LinearMap.BilinForm.orthogonal (Q₁.prod Q₂).polarBilin
        (LinearMap.range (Isometry.inl Q₁ Q₂).toLinearMap))).IsometryEquiv Q₂ :=
  (IsometryEquiv.restrictOfEq (Q₁.prod Q₂) (orthogonal_polarBilin_range_inl Q₁ Q₂ hQ₁)).trans
    ((Isometry.inr Q₁ Q₂).equivRestrictRange LinearMap.inr_injective).symm

/-- The inverse of `orthogonalRangeInlEquiv` places a vector in the second summand `(0, m₂)`. -/
@[simp]
theorem coe_orthogonalRangeInlEquiv_symm_apply
    (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) (hQ₁ : Q₁.polarBilin.Nondegenerate)
    (m₂ : M₂) :
    ((orthogonalRangeInlEquiv Q₁ Q₂ hQ₁).symm m₂ : M₁ × M₂) = (0, m₂) := by
  dsimp only [orthogonalRangeInlEquiv]
  rw [IsometryEquiv.symm_trans_apply, IsometryEquiv.coe_restrictOfEq_symm_apply,
    IsometryEquiv.symm_symm]
  exact ((Isometry.inr Q₁ Q₂).coe_equivRestrictRange_apply _ m₂).trans (Isometry.inr_apply Q₁ Q₂ m₂)

/-- Evaluating `orthogonalRangeInlEquiv` returns the second coordinate of the ambient vector. -/
@[simp]
theorem orthogonalRangeInlEquiv_apply
    (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) (hQ₁ : Q₁.polarBilin.Nondegenerate)
    (x : LinearMap.BilinForm.orthogonal (Q₁.prod Q₂).polarBilin
      (LinearMap.range (Isometry.inl Q₁ Q₂).toLinearMap)) :
    orthogonalRangeInlEquiv Q₁ Q₂ hQ₁ x = (x : M₁ × M₂).2 := by
  have h := congrArg
    (fun v : LinearMap.BilinForm.orthogonal (Q₁.prod Q₂).polarBilin
      (LinearMap.range (Isometry.inl Q₁ Q₂).toLinearMap) ↦ (v : M₁ × M₂).2)
    ((orthogonalRangeInlEquiv Q₁ Q₂ hQ₁).symm_apply_apply x)
  rw [coe_orthogonalRangeInlEquiv_symm_apply] at h
  exact h

end OrthogonalRangeInlForm

section OrthogonalRangeSplitting

variable {K W V : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V}

/-- For an isometry `f : Q_W →qᵢ Q_V` out of a finite-dimensional nondegenerate quadratic space,
`range f` and its polar orthogonal complement are complementary in `V`. -/
theorem Isometry.isCompl_orthogonal_range (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) :
    IsCompl (LinearMap.range f.toLinearMap)
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)) := by
  have : FiniteDimensional K (LinearMap.range f.toLinearMap) :=
    Module.Finite.equiv
      (f.equivRestrictRange (f.injective_of_radical_eq_bot hW.radical_eq_bot)).toLinearEquiv
  exact (f.nondegenerate_restrict_range hW).isCompl_orthogonal

/-- The orthogonal splitting `Q_W ⊥ Q_V|_{(range f)^⊥} ≃qᵢ Q_V` induced by an isometry
`f : Q_W →qᵢ Q_V` out of a finite-dimensional nondegenerate quadratic space. -/
noncomputable def Isometry.prodOrthogonalEquiv (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) :
    (Q_W.prod (Q_V.restrict
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin
        (LinearMap.range f.toLinearMap)))).IsometryEquiv Q_V :=
  ((f.equivRestrictRange (f.injective_of_radical_eq_bot hW.radical_eq_bot)).prod
      (IsometryEquiv.refl _)).trans
    (IsometryEquiv.prodRestrictOrthogonal Q_V (LinearMap.range f.toLinearMap)
      (f.isCompl_orthogonal_range hW))

/-- Evaluating `prodOrthogonalEquiv` adds the embedded first component and the orthogonal second
component. -/
@[simp]
theorem Isometry.prodOrthogonalEquiv_apply (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (x : W × LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)) :
    f.prodOrthogonalEquiv hW x = f x.1 + (x.2 : V) := by
  simp [Isometry.prodOrthogonalEquiv]

/-- The inverse splitting `prodOrthogonalEquiv.symm` sends `f w` to `(w, 0)`. -/
@[simp]
theorem Isometry.prodOrthogonalEquiv_symm_apply (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (w : W) :
    (f.prodOrthogonalEquiv hW).symm (f w) = (w, 0) :=
  (f.prodOrthogonalEquiv hW).symm_apply_eq.mpr (by simp)

/-- The inverse splitting `prodOrthogonalEquiv.symm` sends a vector in `(range f)^⊥` to
`(0, u)`. -/
@[simp]
theorem Isometry.prodOrthogonalEquiv_symm_apply_orthogonal (f : Q_W →qᵢ Q_V)
    (hW : Q_W.Nondegenerate)
    (u : LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)) :
    (f.prodOrthogonalEquiv hW).symm u = (0, u) :=
  (f.prodOrthogonalEquiv hW).symm_apply_eq.mpr (by simp)

/-- Two `K`-linear maps out of `V` agree when they agree on `range f` and on `(range f)^⊥`. -/
theorem Isometry.ext_of_prodOrthogonalEquiv
    {U : Type*} [AddCommMonoid U] [Module K U]
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) {φ ψ : V →ₗ[K] U}
    (h1 : ∀ w : W, φ (f w) = ψ (f w))
    (h2 : ∀ v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap),
      φ v = ψ v) :
    φ = ψ := by
  ext v
  obtain ⟨⟨w, u⟩, rfl⟩ := (f.prodOrthogonalEquiv hW).toLinearEquiv.surjective v
  simp [h1 w, h2 u u.property]

end OrthogonalRangeSplitting

section StabilizerHom

open TauCeti.QuadraticMap (orthogonalGroup specialOrthogonalGroup
  specialOrthogonalGroup_le_orthogonalGroup)

variable {K W V : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V}

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)` associated to an isometry `f : Q_W →qᵢ Q_V` out
of a finite-dimensional nondegenerate quadratic space, extending by the identity on
`(range f)^⊥`. -/
noncomputable def Isometry.stabilizerHom (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) :
    specialOrthogonalGroup Q_W →* specialOrthogonalGroup Q_V :=
  ((f.prodOrthogonalEquiv hW).specialOrthogonalGroupCongr :
      specialOrthogonalGroup (Q_W.prod (Q_V.restrict
        (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)))) →*
        specialOrthogonalGroup Q_V).comp
    (specialOrthogonalGroupProdInl Q_W (Q_V.restrict
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap))))

/-- On the embedded subspace `range f`, `f.stabilizerHom hW g` acts via `g`. -/
@[simp]
theorem Isometry.stabilizerHom_apply_apply (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (g : specialOrthogonalGroup Q_W) (w : W) :
    (f.stabilizerHom hW g : V ≃ₗ[K] V) (f w) = f ((g : W ≃ₗ[K] W) w) := by
  simp [Isometry.stabilizerHom, IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]

/-- On the orthogonal complement `(range f)^⊥`, `f.stabilizerHom hW g` acts as the identity. -/
@[simp]
theorem Isometry.stabilizerHom_apply_of_mem_orthogonal (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (g : specialOrthogonalGroup Q_W) {v : V}
    (hv : v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)) :
    (f.stabilizerHom hW g : V ≃ₗ[K] V) v = v := by
  have hu : (f.prodOrthogonalEquiv hW).symm v = (0, ⟨v, hv⟩) :=
    f.prodOrthogonalEquiv_symm_apply_orthogonal hW ⟨v, hv⟩
  simp [Isometry.stabilizerHom, IsometryEquiv.coe_specialOrthogonalGroupCongr_apply, hu]

omit [FiniteDimensional K V] in
/-- Two elements of `SO(Q_V)` agree when they agree on `range f` and on `(range f)^⊥`. -/
theorem Isometry.ext_specialOrthogonalGroup
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) {g₁ g₂ : specialOrthogonalGroup Q_V}
    (h1 : ∀ w : W, (g₁ : V ≃ₗ[K] V) (f w) = (g₂ : V ≃ₗ[K] V) (f w))
    (h2 : ∀ v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap),
      (g₁ : V ≃ₗ[K] V) v = (g₂ : V ≃ₗ[K] V) v) :
    g₁ = g₂ :=
  Subtype.ext <| LinearEquiv.toLinearMap_injective <|
    f.ext_of_prodOrthogonalEquiv hW h1 h2

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)` is injective. -/
theorem Isometry.stabilizerHom_injective (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) :
    Function.Injective (f.stabilizerHom hW) :=
  (f.prodOrthogonalEquiv hW).specialOrthogonalGroupCongr.injective.comp
    (specialOrthogonalGroupProdInl_injective Q_W _)

/-- **Image of the stabilizer embedding.** When `Q_V` is nondegenerate, an element of `SO(Q_V)`
lies in the image of `f.stabilizerHom hW` if and only if it fixes `(range f)^⊥` pointwise. -/
theorem Isometry.mem_range_stabilizerHom_iff (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (hV : Q_V.Nondegenerate) {h : specialOrthogonalGroup Q_V} :
    h ∈ (f.stabilizerHom hW).range ↔
      ∀ v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap),
        (h : V ≃ₗ[K] V) v = v := by
  constructor
  · rintro ⟨g, rfl⟩ v hv
    exact f.stabilizerHom_apply_of_mem_orthogonal hW g hv
  · intro hfix
    set O := LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)
    set e := f.prodOrthogonalEquiv hW
    set h' : specialOrthogonalGroup (Q_W.prod (Q_V.restrict O)) :=
      e.specialOrthogonalGroupCongr.symm h
    have hBnd : Q_V.polarBilin.Nondegenerate := nondegenerate_polar_iff.mpr hV
    have hOO : LinearMap.BilinForm.orthogonal Q_V.polarBilin O =
        LinearMap.range f.toLinearMap :=
      LinearMap.BilinForm.orthogonal_orthogonal_of_isCompl Q_V.polarBilin
        Q_V.isSymm_polarBilin.isRefl hBnd.2 _ (f.isCompl_orthogonal_range hW)
    have hrange : (LinearMap.range f.toLinearMap).map (h : V ≃ₗ[K] V).toLinearMap =
        LinearMap.range f.toLinearMap :=
      TauCeti.QuadraticMap.map_eq_of_eqOn_orthogonal_polarBilin
        (specialOrthogonalGroup_le_orthogonalGroup Q_V h.property) hOO hfix
    have hinvariant : ∀ w : W, ((h' : (W × O) ≃ₗ[K] W × O) (w, 0)).2 = 0 := by
      intro w
      have hw : (h : V ≃ₗ[K] V) (f w) ∈ LinearMap.range f.toLinearMap := by
        rw [← hrange]
        exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ w)
      obtain ⟨w', hw'⟩ := hw
      rw [Isometry.coe_toLinearMap] at hw'
      have h'' : (h' : (W × O) ≃ₗ[K] W × O) (w, 0) = (w', 0) := by
        simp [h', e, O, ← hw']
      rw [h'']
    have hfix' : ∀ u : O, (h' : (W × O) ≃ₗ[K] W × O) (0, u) = (0, u) := by
      intro u
      simp [h', e, O, hfix u u.property]
    obtain ⟨g₁, hmain⟩ :=
      exists_specialOrthogonalGroupProd_one_of_preserves_inl_of_fixes_inr Q_W _ h' hinvariant hfix'
    refine ⟨g₁, ?_⟩
    have hcongr := congrArg e.specialOrthogonalGroupCongr hmain
    simpa [Isometry.stabilizerHom, specialOrthogonalGroupProdInl, h'] using hcongr

/-- **Intertwining of stabilizer embeddings.** Any pair of isometric equivalences `(e_W, e_V)`
intertwining two isometric embeddings `f` and `f'` intertwines their stabilizer embeddings
`SO(Q_W) →* SO(Q_V)` and `SO(Q_W') →* SO(Q_V')`. -/
theorem Isometry.specialOrthogonalGroupCongr_stabilizerHom
    {W' V' : Type*} [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {Q_W' : QuadraticForm K W'} {Q_V' : QuadraticForm K V'}
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (f' : Q_W' →qᵢ Q_V') (hW' : Q_W'.Nondegenerate)
    (e_W : Q_W.IsometryEquiv Q_W') (e_V : Q_V.IsometryEquiv Q_V')
    (hcomm : e_V.toIsometry.comp f = f'.comp e_W.toIsometry)
    (g : specialOrthogonalGroup Q_W) :
    e_V.specialOrthogonalGroupCongr (f.stabilizerHom hW g) =
      f'.stabilizerHom hW' (e_W.specialOrthogonalGroupCongr g) := by
  have himg (w : W) : e_V (f w) = f' (e_W w) := DFunLike.congr_fun hcomm w
  have horth_eq :
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)).map
          e_V.toLinearMap =
        LinearMap.BilinForm.orthogonal Q_V'.polarBilin (LinearMap.range f'.toLinearMap) := by
    have he_V : e_V.toLinearMap = e_V.toIsometry.toLinearMap := rfl
    have he_W : e_W.toIsometry.toLinearMap = (e_W.toLinearEquiv : W →ₗ[K] W') := rfl
    refine (e_V.map_orthogonal_polarBilin (LinearMap.range f.toLinearMap)).trans ?_
    congr 1
    rw [he_V, ← LinearMap.range_comp, ← Isometry.toLinearMap_comp, hcomm,
      Isometry.toLinearMap_comp, he_W, LinearEquiv.range_comp]
  have horth {v' : V'}
      (hv' : v' ∈ LinearMap.BilinForm.orthogonal Q_V'.polarBilin (LinearMap.range f'.toLinearMap)) :
      e_V.symm v' ∈
        LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap) := by
    rwa [← horth_eq, Submodule.mem_map_equiv] at hv'
  refine f'.ext_specialOrthogonalGroup hW' ?_ ?_
  · intro w'
    have hsymm : e_V.symm (f' w') = f (e_W.symm w') :=
      e_V.symm_apply_eq.mpr (by simpa using (himg (e_W.symm w')).symm)
    simp [hsymm, himg, IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]
  · intro v' hv'
    simp [hv', f.stabilizerHom_apply_of_mem_orthogonal hW g (horth hv'),
      IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]

/-- For the first-summand embedding `Isometry.inl Q₁ Q₂`, `stabilizerHom` equals the product
inclusion `(g, 1)`. -/
@[simp]
theorem Isometry.stabilizerHom_inl
    (Q₁ : QuadraticForm K W) (Q₂ : QuadraticForm K V)
    (h₁ : Q₁.Nondegenerate) (g : specialOrthogonalGroup Q₁) :
    (Isometry.inl Q₁ Q₂).stabilizerHom h₁ g = specialOrthogonalGroupProd Q₁ Q₂ (g, 1) := by
  refine (Isometry.inl Q₁ Q₂).ext_specialOrthogonalGroup h₁ ?_ ?_
  · intro w
    rw [(Isometry.inl Q₁ Q₂).stabilizerHom_apply_apply h₁ g w]
    simp
  · intro v hv
    rw [(Isometry.inl Q₁ Q₂).stabilizerHom_apply_of_mem_orthogonal h₁ g hv]
    have hv' : v ∈ LinearMap.range (Isometry.inr Q₁ Q₂).toLinearMap :=
      (orthogonal_polarBilin_range_inl Q₁ Q₂ (nondegenerate_polar_iff.mpr h₁)) ▸ hv
    obtain ⟨m₂, rfl⟩ := hv'
    simp

end StabilizerHom

end QuadraticMap
