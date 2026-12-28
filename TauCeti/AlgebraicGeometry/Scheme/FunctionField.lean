/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs

/-!
# The function field of an integral scheme

On any nonempty open of an integral scheme, finitely many nonzero rational functions can be
represented by units after shrinking to an affine open.

Let `X` be an integral scheme locally of finite type over a field `k`. The function field `k(X)`
is the fraction field of `Γ(X, U)` for every nonempty affine open `U`, and `Γ(X, U)` is a finitely
generated `k`-algebra. Hence `k(X)` is essentially of finite type over `k`, and its transcendence
degree is the Krull dimension of `Γ(X, U)` (Noether normalization), which is the dimension of `U`,
which is the dimension of `X`:

`dim X = trdeg_k k(X)`.

In particular, `X` is a curve (has dimension one) exactly when `k(X)` is an algebraic function
field of one variable over `k`. This is what lets the function-field theory (places, repartitions,
Weil differentials, the Riemann–Roch theorem of function fields) be applied to integral curves.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_isAffineOpen_isUnit_germ_eq`: finitely many nonzero
  rational functions have unit representatives on a common nonempty affine subopen;
* `TauCeti.AlgebraicGeometry.essFiniteType_functionField`: `k(X)` is essentially of finite
  type over `k`;
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField`:
  `dim X = trdeg_k k(X)`;
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_height_genericPoint`:
  `dim X` is the finite height of its generic point;
* `AlgebraicGeometry.Scheme.Hom.exists_topologicalKrullDim_eq_natCast`: the dimension of an
  integral scheme locally of finite type over a field is finite;
* `TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff`: `k(X)` is an algebraic
  function field over `k` if and only if `X` has dimension one;
  `isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one` reads the
  dimension off the codimensions of the points.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Proposition 1.8A and Exercise II.3.20.
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0) (dimension and
  transcendence degree of finitely generated domains)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- Finitely many nonzero rational functions on an integral scheme can be represented by
units on a nonempty affine subopen of any given nonempty open. -/
theorem exists_isAffineOpen_isUnit_germ_eq (X : Scheme.{u}) [IsIntegral X] (V : X.Opens)
    [Nonempty V] {ι : Type*} [Finite ι] (b : ι → X.functionField) (hb : ∀ i, b i ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U), U ≤ V ∧
      ∃ a : ι → Γ(X, U), ∀ i, X.germToFunctionField U (a i) = b i ∧ IsUnit (a i) := by
  have hex (i : ι) : ∃ (W : X.Opens) (hW : Nonempty W) (a : Γ(X, W)),
      X.germToFunctionField W a = b i ∧ IsUnit a := by
    obtain ⟨W, _, a, hW, ha⟩ := exists_isUnit_germ_eq X (b i) (hb i)
    exact ⟨W, hW, a, ha⟩
  choose W hW a ha using hex
  let := Fintype.ofFinite ι
  have hη : genericPoint X ∈ V ⊓ ⨅ i, W i := by
    refine ⟨TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V, ?_⟩
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    intro i
    let : Nonempty (W i) := hW i
    exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (W i)
  obtain ⟨U, hU, hηU, hle⟩ := exists_isAffineOpen_mem_and_subset hη
  let : Nonempty U := ⟨⟨_, hηU⟩⟩
  let j (i : ι) : U ⟶ W i := homOfLE (hle.trans (inf_le_right.trans (iInf_le W i)))
  refine ⟨U, hU, inferInstance, hle.trans inf_le_left, fun i ↦
    X.presheaf.map (j i).op (a i), fun i ↦ ⟨?_, (ha i).2.map (X.presheaf.map (j i).op).hom⟩⟩
  exact (X.presheaf.germ_res_apply (j i) _ hηU (a i)).trans (ha i).1

end AlgebraicGeometry.Scheme

namespace TauCeti

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- An integral scheme locally of finite type over `k` has a finitely generated `k`-algebra with
fraction field `k(X)` and Krull dimension `dim X`: the sections over any nonempty affine open. -/
private lemma exists_finiteType_isFractionRing_functionField :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (_ : Algebra A X.functionField) (_ : IsScalarTower k A X.functionField)
      (_ : Algebra.FiniteType k A) (_ : IsFractionRing A X.functionField),
      topologicalKrullDim X = ringKrullDim A := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty {x : X // x ∈ (U : Set X)} := ⟨⟨x, hxU⟩⟩
  -- The base ring maps to `Γ(X, U)` through `Γ(Spec k, ⊤)`.
  let φ : k →+* Γ(X, U) :=
    ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let _ : Algebra k Γ(X, U) := φ.toAlgebra
  have hft : Algebra.FiniteType k Γ(X, U) :=
    (X ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE hU
  have htower : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k X U)
  refine ⟨Γ(X, U), inferInstance, inferInstance, inferInstance, inferInstance, htower, hft,
    functionField_isFractionRing_of_isAffineOpen X U hU, ?_⟩
  -- The nonempty open `U` of the irreducible space `X` has the dimension of `X`, and `U` is
  -- homeomorphic to `Spec Γ(X, U)`.
  exact (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (X ↘ Spec (.of k)) U.isOpen.isOpenEmbedding_subtypeVal).symm.trans
    ((IsAffineOpen.isoSpec hU).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _))

/-- The function field of an integral scheme locally of finite type over a field `k` is
essentially of finite type over `k`: it is a localization of a finitely generated `k`-algebra. -/
instance essFiniteType_functionField : Algebra.EssFiniteType k X.functionField := by
  obtain ⟨A, _, _, _, _, _, _, _, -⟩ := exists_finiteType_isFractionRing_functionField k (X := X)
  have : Algebra.EssFiniteType A X.functionField :=
    .of_isLocalization X.functionField (nonZeroDivisors A)
  exact .comp k A X.functionField

/-- **Dimension is transcendence degree.** An integral scheme locally of finite type over a field
`k` has dimension the transcendence degree of its function field over `k`. -/
theorem topologicalKrullDim_eq_toNat_trdeg_functionField :
    topologicalKrullDim X = (Algebra.trdeg k X.functionField).toNat := by
  obtain ⟨A, _, _, _, _, _, _, _, hdim⟩ := exists_finiteType_isFractionRing_functionField k (X := X)
  rw [hdim, ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A X.functionField]

include k in
/-- The dimension of an integral scheme locally of finite type over a field is the finite
height of its generic point. -/
theorem topologicalKrullDim_eq_toNat_height_genericPoint :
    topologicalKrullDim X = (Order.height (genericPoint X)).toNat := by
  have h := topologicalKrullDim_eq_toNat_trdeg_functionField k (X := X)
  rw [← (genericPoint_spec X).height_eq_topologicalKrullDim] at h
  have hh : Order.height (genericPoint X) = (Algebra.trdeg k X.functionField).toNat := by
    exact_mod_cast h
  rw [hh, ENat.toNat_natCast]
  exact topologicalKrullDim_eq_toNat_trdeg_functionField k

/-- **Curves have algebraic function fields.** An integral scheme locally of finite type over a
field `k` has dimension one exactly when its function field is an algebraic function field of one
variable over `k`. -/
theorem isFunctionField_functionField_iff :
    IsFunctionField k X.functionField ↔ topologicalKrullDim X = 1 := by
  rw [isFunctionField_iff_trdeg_eq_one, topologicalKrullDim_eq_toNat_trdeg_functionField k,
    Nat.cast_eq_one, Cardinal.toNat_eq_one]

/-- An integral scheme locally of finite type over `k` all of whose points have codimension at
most one, one of them exactly one, is a curve: its function field is an algebraic function field
of one variable over `k`. -/
theorem isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one
    (hX : ∀ y : X, Order.coheight y ≤ 1) {x₀ : X} (hx₀ : Order.coheight x₀ = 1) :
    IsFunctionField k X.functionField := by
  refine (isFunctionField_functionField_iff k).mpr (le_antisymm ?_ ?_)
  · exact TauCeti.topologicalKrullDim_le_of_forall_coheight_le hX
  · have h := coheight_le_topologicalKrullDim x₀
    rw [hx₀] at h
    exact_mod_cast h

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

/-- The absolute dimension of an integral scheme locally of finite type over a field is finite. -/
theorem exists_topologicalKrullDim_eq_natCast {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  let : X.Over (Spec (.of k)) := ⟨q⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType q›
  exact ⟨_, TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k⟩

end AlgebraicGeometry.Scheme.Hom
