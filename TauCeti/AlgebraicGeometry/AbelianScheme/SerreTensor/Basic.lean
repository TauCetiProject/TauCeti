/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianScheme.Biproduct
public import TauCeti.AlgebraicGeometry.AbelianScheme.Idempotent
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Endomorphism
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.SerreTensor

/-!
# The Serre tensor construction for abelian schemes

Let `S` be an arbitrary scheme, `A` a commutative abelian scheme over `S`, `R` an associative ring
with a ring homomorphism `ρ : R →+* End A`, and `M` a finite projective right `R`-module. The points
`A(T)` form a left `R`-module for every `S`-scheme `T`. This file constructs an abelian scheme
`M ⊗_R A` over `S` which represents the presheaf `T ↦ M ⊗_R A(T)`, together with its universal
balanced map. No commutativity of `R`, no constancy of the rank of `M`, and no reducedness or
Noetherian hypothesis on `S` is needed. Commutativity of `A` is taken as an instance argument.

A splitting `x = ∑ i, v i · f i x` of `M`, which presents `M` as a direct summand of `Rⁿ`, gives the
projector `e = (f i (v j))` on `Rⁿ` and hence, by the matrix action, an idempotent endomorphism of
`Aⁿ`. The scheme-theoretic kernel of `1 - e` in `Aⁿ` is a retract of `Aⁿ`, hence an abelian scheme,
and it represents the tensor product. Any two splittings give canonically isomorphic abelian schemes
because the universal balanced map determines the representing object
(`TauCeti.BalancedHom.IsUniversal.uniqueUpToIso`).

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorOfSplitting`: the abelian scheme given by a
  splitting of `M`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensor ρ M`: the Serre tensor `M ⊗_R A`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorBalancedHom ρ M`: its universal balanced map,
  which sends `m` to the homomorphism `x ↦ m ⊗ x` from `A` to `M ⊗_R A`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorPointsEquiv`: `M ⊗_R A(T) ≃+ (M ⊗_R A)(T)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorPointsEquivHomDual`:
  `(M ⊗_R A)(T) ≃+ Hom_R(M*, A(T))`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorIsoOfIsUniversal`: the comparison with any
  other abelian scheme which has a universal balanced map.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorBaseChangeIso`: base change.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isSerreTensor_serreTensorBalancedHom`: the abelian scheme
  `M ⊗_R A` represents `T ↦ M ⊗_R A(T)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isSheaf_fppfTopology_pointsTensorPresheaf`: the presheaf
  `T ↦ M ⊗_R A(T)` is an fppf sheaf.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2 and its proof, and Theorem 7.5.
* C.-L. Chai, B. Conrad and F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj MulOpposite

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe w v u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S T : Scheme.{u}} {A : AbelianScheme S} [IsCommMonObj A.toOver] {R : Type v} [Ring R]
  (ρ : R →+* End (CommGrp.mk A.toOver))

/-! ### The abelian scheme of a splitting -/

section Splitting

variable {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M] {n : ℕ} {v : Fin n → M}
  {f : Fin n → BimoduleRightDual R M} (h : ∀ x, ∑ i, op (f i x) • v i = x)

/-- **The Serre tensor of a splitting.** Let the right module `M` be split by vectors `v i` and
linear forms `f i` with `x = ∑ i, v i · f i x`. The projector `(f i (v j))` acts on `Aⁿ`, and the
scheme-theoretic kernel of `1` minus this endomorphism is an abelian scheme. -/
def serreTensorOfSplitting : AbelianScheme S :=
  ofIdempotent (A.pow n) (powMatrixAction n ρ (BimoduleRightDual.projector v f))
    ((BimoduleRightDual.isIdempotentElem_projector h).map (powMatrixAction n ρ))

instance isCommMonObj_serreTensorOfSplitting :
    IsCommMonObj (serreTensorOfSplitting ρ h).toOver :=
  inferInstanceAs (IsCommMonObj (ofIdempotent _ _ _).toOver)

/-- The inclusion of the Serre tensor of a splitting in the power `Aⁿ`. -/
def serreTensorOfSplittingι :
    CommGrp.mk (serreTensorOfSplitting ρ h).toOver ⟶ CommGrp.mk (A.pow n).toOver :=
  ofIdempotentι _ _ _

/-- The retraction of the power `Aⁿ` onto the Serre tensor of a splitting. -/
def serreTensorOfSplittingπ :
    CommGrp.mk (A.pow n).toOver ⟶ CommGrp.mk (serreTensorOfSplitting ρ h).toOver :=
  ofIdempotentπ _ _ _

@[reassoc (attr := simp)]
theorem serreTensorOfSplittingι_comp_π :
    serreTensorOfSplittingι ρ h ≫ serreTensorOfSplittingπ ρ h = 𝟙 _ :=
  ofIdempotentι_comp_π _ _ _

@[reassoc (attr := simp)]
theorem serreTensorOfSplittingπ_comp_ι :
    serreTensorOfSplittingπ ρ h ≫ serreTensorOfSplittingι ρ h =
      (powMatrixAction n ρ (BimoduleRightDual.projector v f)).asHom :=
  ofIdempotentπ_comp_ι _ _ _

/-- The Serre tensor of a splitting is a closed subgroup scheme of `Aⁿ`. -/
instance isClosedImmersion_serreTensorOfSplittingι :
    IsClosedImmersion (serreTensorOfSplittingι ρ h).hom.hom.hom.left :=
  isClosedImmersion_ofIdempotentι _ _ _

/-- The balanced map from `M` to the homomorphisms from `A` to the Serre tensor of a splitting: a
vector `m` sends a point `x` of `A` to the image under the retraction of the point `(f i m · x)` of
`Aⁿ`. -/
def serreTensorOfSplittingBalancedHom :
    BalancedHom ρ M (CommGrp.mk (serreTensorOfSplitting ρ h).toOver) :=
  .ofSplitting ρ f (A.powBicone n) (serreTensorOfSplittingπ ρ h)

/-- The value at `m` of the balanced map of a splitting is the homomorphism `x ↦ (f i m · x)` from
`A` to `Aⁿ`, followed by the retraction. -/
theorem serreTensorOfSplittingBalancedHom_val_apply (m : M) :
    (serreTensorOfSplittingBalancedHom ρ h).val m =
      (∑ i, (ρ (f i m)).asHom ≫ (A.powBicone n).ι i) ≫ serreTensorOfSplittingπ ρ h :=
  BalancedHom.ofSplitting_val_apply f _ m

/-- The coordinate `i` in `Aⁿ` of the value at `m` of the balanced map of a splitting is
`x ↦ f i m · x`. -/
@[simp]
theorem serreTensorOfSplittingBalancedHom_val_apply_comp_ι_comp_powProj (m : M) (i : Fin n) :
    (serreTensorOfSplittingBalancedHom ρ h).val m ≫ serreTensorOfSplittingι ρ h ≫
      homEquivCommGrp _ _ (A.powProj i) = (ρ (f i m)).asHom :=
  -- The point of `A.powBicone n` is `Aⁿ` by definition, and its projections are the `A.powProj i`
  -- (`powBicone_π`).
  BalancedHom.ofSplitting_val_apply_comp_π h (A.powBiconeIsBilimit n)
    ((serreTensorOfSplittingπ_comp_ι ρ h).trans
      (congrArg End.asHom (powMatrixAction_apply ρ _))) m i

/-- The balanced map of a splitting is universal. -/
theorem isUniversal_serreTensorOfSplittingBalancedHom :
    (serreTensorOfSplittingBalancedHom ρ h).IsUniversal :=
  BalancedHom.isUniversal_ofSplitting h (A.powBiconeIsBilimit n)
    (serreTensorOfSplittingι_comp_π ρ h)
    ((serreTensorOfSplittingπ_comp_ι ρ h).trans (congrArg End.asHom (powMatrixAction_apply ρ _)))

end Splitting

/-! ### The Serre tensor -/

variable (M : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
  [Module.Projective Rᵐᵒᵖ M]

variable (R) in
/-- The splitting `x = ∑ i, v i · f i x` of a finite projective right `R`-module `M`, given by `n`,
the vectors `v` and the linear forms `f`, which is chosen in the construction of `serreTensor`. -/
def serreTensorSplitting :
    {s : Σ n : ℕ, (Fin n → M) × (Fin n → BimoduleRightDual R M) //
      ∀ x, ∑ i, op (s.2.2 i x) • s.2.1 i = x} :=
  let h := BimoduleRightDual.exists_sum_op_dual_smul_eq (S := R) (V := M)
  ⟨⟨_, _, _⟩, h.choose_spec.choose_spec.choose_spec⟩

/-- **The Serre tensor construction.** For a commutative abelian scheme `A` over `S` with an action
`ρ : R →+* End A` of a ring `R`, and a finite projective right `R`-module `M`, this is the abelian
scheme `M ⊗_R A` over `S`. It represents `T ↦ M ⊗_R A(T)` by
`isSerreTensor_serreTensorBalancedHom`. The construction chooses a splitting of `M`; a different
choice gives a canonically isomorphic abelian scheme by `serreTensorIsoOfIsUniversal`. -/
def serreTensor : AbelianScheme S :=
  serreTensorOfSplitting ρ (serreTensorSplitting R M).property

/-- The Serre tensor is the abelian scheme of the chosen splitting of `M`. -/
theorem serreTensor_def :
    serreTensor ρ M = serreTensorOfSplitting ρ (serreTensorSplitting R M).property :=
  (rfl)

-- The next declarations are those of the chosen splitting. Their types agree with the ones stated
-- by `serreTensor_def`, which holds by definition.
instance isCommMonObj_serreTensor : IsCommMonObj (serreTensor ρ M).toOver :=
  isCommMonObj_serreTensorOfSplitting ρ (serreTensorSplitting R M).property

/-- The universal balanced map of the Serre tensor `M ⊗_R A`: it sends a vector `m` to the
homomorphism `x ↦ m ⊗ x` from `A` to `M ⊗_R A`. -/
def serreTensorBalancedHom : BalancedHom ρ M (CommGrp.mk (serreTensor ρ M).toOver) :=
  serreTensorOfSplittingBalancedHom ρ (serreTensorSplitting R M).property

/-- The balanced map of the Serre tensor is universal among commutative group schemes. -/
theorem isUniversal_serreTensorBalancedHom : (serreTensorBalancedHom ρ M).IsUniversal :=
  isUniversal_serreTensorOfSplittingBalancedHom ρ (serreTensorSplitting R M).property

/-- **The Serre tensor `M ⊗_R A` represents the presheaf `T ↦ M ⊗_R A(T)`.** -/
theorem isSerreTensor_serreTensorBalancedHom :
    IsSerreTensor (serreTensorBalancedHom ρ M) :=
  (isUniversal_serreTensorBalancedHom ρ M).isSerreTensor

/-- The Serre tensor is a closed subgroup scheme and a retract of a power of `A`. -/
theorem exists_isClosedImmersion_serreTensor_pow :
    ∃ (n : ℕ) (i : CommGrp.mk (serreTensor ρ M).toOver ⟶ CommGrp.mk (A.pow n).toOver)
      (r : CommGrp.mk (A.pow n).toOver ⟶ CommGrp.mk (serreTensor ρ M).toOver),
      IsClosedImmersion i.hom.hom.hom.left ∧ i ≫ r = 𝟙 _ :=
  let h := (serreTensorSplitting R M).property
  ⟨_, serreTensorOfSplittingι ρ h, serreTensorOfSplittingπ ρ h,
    isClosedImmersion_serreTensorOfSplittingι ρ h, serreTensorOfSplittingι_comp_π ρ h⟩

/-- **The points of the Serre tensor**: `M ⊗_R A(T) ≃+ (M ⊗_R A)(T)` for every `S`-scheme `T`. -/
def serreTensorPointsEquiv (T : (Over S)ᵒᵖ) :
    BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T) ≃+
      Additive (T.unop ⟶ (serreTensor ρ M).toOver) :=
  (isSerreTensor_serreTensorBalancedHom ρ M).pointsEquiv T

/-- The points of the Serre tensor are identified by the comparison `m ⊗ x ↦ x ≫ β m` of its
universal balanced map `β`. -/
theorem serreTensorPointsEquiv_apply {T : (Over S)ᵒᵖ}
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    serreTensorPointsEquiv ρ M T z = pointsTensorHom (serreTensorBalancedHom ρ M) T z :=
  (isSerreTensor_serreTensorBalancedHom ρ M).pointsEquiv_apply z

/-- The identification `M ⊗_R A(T) ≃+ (M ⊗_R A)(T)` is natural in `T`. -/
theorem toMul_serreTensorPointsEquiv_map {T T' : (Over S)ᵒᵖ} (t : T ⟶ T')
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    (serreTensorPointsEquiv ρ M T'
      (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom z)).toMul =
        t.unop ≫ (serreTensorPointsEquiv ρ M T z).toMul := by
  rw [serreTensorPointsEquiv_apply, serreTensorPointsEquiv_apply]
  exact toMul_pointsTensorHom_map _ t z

variable {ρ M} in
/-- A pure tensor `m ⊗ x` corresponds to the image of the point `x` under the homomorphism
`serreTensorBalancedHom ρ M m` from `A` to `M ⊗_R A`. -/
@[simp]
theorem toMul_serreTensorPointsEquiv_tmul {T : (Over S)ᵒᵖ} (m : M)
    (x : (pointsModule ρ).obj T) :
    (serreTensorPointsEquiv ρ M T (BalancedTensorProduct.tmul ℤ R m x)).toMul =
      (pointsModuleEquiv ρ T x).toMul ≫
        ((serreTensorBalancedHom ρ M).val m).hom.hom.hom := by
  rw [serreTensorPointsEquiv_apply, pointsTensorHom_tmul, CommGrp.pointsPostcomp_apply,
    toMul_ofMul]

/-- **The points of the Serre tensor as homomorphisms from the dual module**:
`(M ⊗_R A)(T) ≃+ Hom_R(M*, A(T))`, where `M* = Hom_{Rᵐᵒᵖ}(M, R)`. -/
def serreTensorPointsEquivHomDual (T : (Over S)ᵒᵖ) :
    Additive (T.unop ⟶ (serreTensor ρ M).toOver) ≃+
      (BimoduleRightDual R M →ₗ[R] (pointsModule ρ).obj T) :=
  (isSerreTensor_serreTensorBalancedHom ρ M).pointsEquivHomDual T

/-- The homomorphism attached to a point `m ⊗ x` is `φ ↦ φ m • x`. -/
@[simp]
theorem serreTensorPointsEquivHomDual_serreTensorPointsEquiv_tmul_apply {T : (Over S)ᵒᵖ} (m : M)
    (x : (pointsModule ρ).obj T) (φ : BimoduleRightDual R M) :
    serreTensorPointsEquivHomDual ρ M T
      (serreTensorPointsEquiv ρ M T (BalancedTensorProduct.tmul ℤ R m x)) φ = φ m • x := by
  rw [serreTensorPointsEquiv_apply]
  exact (isSerreTensor_serreTensorBalancedHom ρ M).pointsEquivHomDual_pointsTensorHom_tmul_apply m
    x φ

/-- The identification `(M ⊗_R A)(T) ≃+ Hom_R(M*, A(T))` is natural in `T`. -/
theorem serreTensorPointsEquivHomDual_comp {T T' : (Over S)ᵒᵖ} (t : T ⟶ T')
    (y : T.unop ⟶ (serreTensor ρ M).toOver) :
    serreTensorPointsEquivHomDual ρ M T' (.ofMul (t.unop ≫ y)) =
      ((pointsModule ρ).map t).hom ∘ₗ serreTensorPointsEquivHomDual ρ M T (.ofMul y) :=
  (isSerreTensor_serreTensorBalancedHom ρ M).pointsEquivHomDual_comp t y

/-- **The presheaf `T ↦ M ⊗_R A(T)` on `S`-schemes is an fppf sheaf**, for a finite projective
module `M`. No sheafification is needed, because the presheaf is represented by the Serre tensor. -/
theorem isSheaf_fppfTopology_pointsTensorPresheaf :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (pointsTensorPresheaf ρ M) :=
  (isSerreTensor_serreTensorBalancedHom ρ M).isSheaf_pointsTensorPresheaf _

/-! ### Uniqueness -/

section Unique

variable {ρ M} {B : AbelianScheme S} [IsCommMonObj B.toOver]
  {β : BalancedHom ρ M (CommGrp.mk B.toOver)} (hβ : β.IsUniversal)

/-- **The Serre tensor is unique up to a unique isomorphism**: it is canonically isomorphic to
every commutative abelian scheme with a universal balanced map, in particular to the abelian scheme
given by any splitting of the module. -/
def serreTensorIsoOfIsUniversal : serreTensor ρ M ≅ B :=
  isoOfCommGrpIso ((isUniversal_serreTensorBalancedHom ρ M).uniqueUpToIso hβ)

/-- The comparison isomorphism carries the balanced map of the Serre tensor to the given one. -/
@[reassoc (attr := simp)]
theorem serreTensorBalancedHom_comp_serreTensorIsoOfIsUniversal_hom (m : M) :
    (serreTensorBalancedHom ρ M).val m ≫
      homEquivCommGrp _ _ (serreTensorIsoOfIsUniversal hβ).hom = β.val m := by
  simp [serreTensorIsoOfIsUniversal]

/-- Homomorphisms out of the Serre tensor agree if they agree on the elements `m ⊗ x`. -/
theorem serreTensor_hom_ext {g g' : serreTensor ρ M ⟶ B}
    (hg : ∀ m, (serreTensorBalancedHom ρ M).val m ≫ homEquivCommGrp _ _ g =
      (serreTensorBalancedHom ρ M).val m ≫ homEquivCommGrp _ _ g') : g = g' :=
  (homEquivCommGrp _ _).injective ((isUniversal_serreTensorBalancedHom ρ M).hom_ext hg)

end Unique

/-! ### Base change -/

section BaseChange

variable (s : T ⟶ S)

-- The argument `γ` below states the target of the base-changed action as the endomorphism ring of
-- `A.baseChange s`; it is otherwise inferred to be that of `(Over.pullback s).obj A.toOver`, from
-- which unification does not recover the abelian scheme.
-- The target of the balanced map is identified with `(Over.pullback s).mapCommGrp.obj _` by
-- `commGrpMk_baseChange_toOver`, which holds by definition.
/-- The base change of the universal balanced map of the Serre tensor `M ⊗_R A`. -/
def serreTensorBalancedHomBaseChange :
    BalancedHom (RingHom.comp («γ» := End (CommGrp.mk (A.baseChange s).toOver))
        (GroupScheme.endBaseChange s A.toOver) ρ) M
      (CommGrp.mk ((serreTensor ρ M).baseChange s).toOver) :=
  BalancedHom.functorMap (Over.pullback s).mapCommGrp
    (fun r ↦ GroupScheme.endBaseChange_apply_asHom s (ρ r)) (serreTensorBalancedHom ρ M)

/-- The base change of the universal balanced map sends `m` to the base change of its value at
`m`. -/
theorem serreTensorBalancedHomBaseChange_val_apply (m : M) :
    (serreTensorBalancedHomBaseChange ρ M s).val m =
      (Over.pullback s).mapCommGrp.map ((serreTensorBalancedHom ρ M).val m) :=
  BalancedHom.functorMap_apply_val_apply (Over.pullback s).mapCommGrp
    (fun r ↦ GroupScheme.endBaseChange_apply_asHom s (ρ r)) (serreTensorBalancedHom ρ M) m

@[simp]
theorem serreTensorBalancedHomBaseChange_val_apply_hom_hom_hom (m : M) :
    ((serreTensorBalancedHomBaseChange ρ M s).val m).hom.hom.hom =
      (Over.pullback s).map ((serreTensorBalancedHom ρ M).val m).hom.hom.hom :=
  congrArg (fun g ↦ g.hom.hom.hom) (serreTensorBalancedHomBaseChange_val_apply ρ M s m)

/-- The base change of the universal balanced map is universal over the new base. -/
theorem isUniversal_serreTensorBalancedHomBaseChange :
    (serreTensorBalancedHomBaseChange ρ M s).IsUniversal :=
  (isUniversal_serreTensorBalancedHom ρ M).functorMap (Over.pullback s).mapCommGrp
    (fun r ↦ GroupScheme.endBaseChange_apply_asHom s (ρ r))

/-- **The Serre tensor commutes with base change**: `M ⊗_R A_T ≅ (M ⊗_R A)_T` for every morphism
`T ⟶ S`. -/
def serreTensorBaseChangeIso :
    serreTensor (RingHom.comp («γ» := End (CommGrp.mk (A.baseChange s).toOver))
        (GroupScheme.endBaseChange s A.toOver) ρ) M ≅
      (serreTensor ρ M).baseChange s :=
  serreTensorIsoOfIsUniversal (isUniversal_serreTensorBalancedHomBaseChange ρ M s)

/-- The base-change isomorphism carries the universal balanced map of `M ⊗_R A_T` to the base change
of that of `M ⊗_R A`. -/
@[reassoc (attr := simp)]
theorem serreTensorBalancedHom_comp_serreTensorBaseChangeIso_hom (m : M) :
    (serreTensorBalancedHom (RingHom.comp («γ» := End (CommGrp.mk (A.baseChange s).toOver))
        (GroupScheme.endBaseChange s A.toOver) ρ) M).val m ≫
      homEquivCommGrp _ _ (serreTensorBaseChangeIso ρ M s).hom =
        (serreTensorBalancedHomBaseChange ρ M s).val m :=
  serreTensorBalancedHom_comp_serreTensorIsoOfIsUniversal_hom _ m

end BaseChange

end TauCeti.AlgebraicGeometry.AbelianScheme

end
