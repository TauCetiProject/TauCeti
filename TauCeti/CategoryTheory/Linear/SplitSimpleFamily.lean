/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.CategoryTheory.Linear.Biproduct
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.IdentityDecomposition
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-!
# Split simple families and dual bases of morphisms over a commutative semiring

Let `C` be a preadditive `R`-linear category over a commutative semiring `R`, and let `S` be an
object with **scalar endomorphisms**: the structure map `algebraMap R (End S)`, `r ↦ r • 𝟙 S`, is
bijective. Then for every object `X` composition defines an `R`-bilinear pairing

`TauCeti.homPairingOfBijective hS X : (S ⟶ X) × (X ⟶ S) → R`,  `f ≫ g = ⟨f, g⟩ • 𝟙 S`,

compatible with composition on the `X` side. No abelian structure and no field is needed.

A family `S : ι → C` is a **split simple family** (`TauCeti.IsSplitSimpleFamily R S`) when every
`S i` has scalar endomorphisms, the family is hom-orthogonal, and every object is isomorphic to a
finite biproduct `⨁ k, S (f k)` of members. Under such an isomorphism a morphism `S i ⟶ X` is a
column of scalars indexed by the summands `k` with `f k = i`, a morphism `X ⟶ S i` is a row of
such scalars, and the composition pairing is their dot product. Hence:

* the Hom modules `S i ⟶ X` and `X ⟶ S i` are free of finite rank, and have bases dual to each
  other under the pairing;
* the composition pairing is perfect, so every basis of `S i ⟶ X` has a dual basis of
  `X ⟶ S i`;
* the **completeness relation** holds: if `b i` is a basis of `S i ⟶ X` with dual family `c i`,
  then `∑ i ∈ s, ∑ j, c i j ≫ b i j = 𝟙 X` for every finite set `s` of indices outside of which
  `X` receives no nonzero morphism from the family;
* for an additive `R`-linear functor `F : C ⥤ D` and objects `T : D` and `B : C`, composition
  `g ⊗ h ↦ h ≫ F.map g` is an isomorphism
  `⨁ i, (S i ⟶ B) ⊗[R] (T ⟶ F.obj (S i)) ≃ₗ[R] (T ⟶ F.obj B)`, whose inverse sends `t` to
  `∑ i ∈ s, ∑ j, b i j ⊗ (t ≫ F.map (c i j))`. This is how morphisms into the image of an object
  under a functor, such as a tensor product with a fixed object, are expanded in bases.

More generally, whenever the composition pairing of `S` and `X` is perfect, a family `c` dual to
a basis `b` of `S ⟶ X` computes coordinates of morphisms `X ⟶ S`, and the canonical element
`∑ k, c k ⊗ b k` of `(X ⟶ S) ⊗ (S ⟶ X)` is natural in `X` and independent of `b`. Both are stated
through an arbitrary bilinear map rather than through the tensor product itself.

Over an algebraically closed field the representatives of the simple classes of a finite
semisimple category whose simple objects have finite-dimensional endomorphism spaces form a split
simple family; see `TauCeti.CategoryTheory.Semisimple.DualBasis`, which develops the field case.
Over a general commutative ring the hypothesis also applies to categories which are not abelian,
such as graded free modules of finite rank over `ℤ`, and it is
the setting in which fusion multiplicities and structure constants of a monoidal category with
finitely many split simple objects are read off as coordinates in bases of Hom modules.

## Main declarations

* `TauCeti.homPairingOfBijective`: the composition pairing of an object with scalar
  endomorphisms, characterized by `TauCeti.homPairingOfBijective_smul_id`;
* `Module.Basis.comp_eq_repr_smul_id`: composing with a dual family extracts coordinates;
* `Module.Basis.sum_homPairingOfBijective_smul_eq`: for a perfect pairing, a dual family spans;
* `Module.Basis.sum_dual_comp` and `Module.Basis.sum_dual_eq`: naturality and basis independence
  of the canonical element;
* `TauCeti.IsSplitSimpleFamily`: the hypothesis on `S : ι → C`;
* `TauCeti.IsSplitSimpleFamily.comp_equiv`: relabel the index type of the family;
* `TauCeti.IsSplitSimpleFamily.of_iso`: transport the family along pointwise isomorphisms,
  with arbitrary label type and no additional categorical equivalence;
* `TauCeti.IsSplitSimpleFamily.map`: a full, faithful, essentially surjective `R`-linear functor
  transports the family to its image `fun i ↦ H.obj (S i)`;
* `TauCeti.IsSplitSimpleFamily.exists_sum_comp_eq_id`: the identity of every object is a finite
  sum of composites through members;
* `TauCeti.IsSplitSimpleFamily.natTrans_ext`: natural transformations out of an additive functor
  that agree on the members are equal;
* `TauCeti.IsSplitSimpleFamily.bijective_map_comp` and
  `TauCeti.IsSplitSimpleFamily.isIso_of_bijective_comp`: representability of the morphisms from the
  values of an additive functor, and invertibility of a morphism, are detected on the members;
* `TauCeti.IsSplitSimpleFamily.exists_dual_bases`, `TauCeti.IsSplitSimpleFamily.free_finite_hom`
  and `TauCeti.IsSplitSimpleFamily.free_finite_homTo`: the Hom modules are free of finite rank, with
  mutually dual bases;
* `TauCeti.IsSplitSimpleFamily.isPerfPair_homPairingOfBijective`: the pairing is perfect, and
  `TauCeti.IsSplitSimpleFamily.exists_homDual` and
  `TauCeti.IsSplitSimpleFamily.exists_homToDual` give the dual basis of any basis;
* `TauCeti.IsSplitSimpleFamily.exists_finset_hom_eq_zero` and
  `TauCeti.IsSplitSimpleFamily.sum_sum_comp_eq_id`: the completeness relation;
* `TauCeti.IsSplitSimpleFamily.finrank_hom_self`, `TauCeti.IsSplitSimpleFamily.finrank_hom_of_ne`,
  `TauCeti.IsSplitSimpleFamily.moduleFinite_hom` and `TauCeti.IsSplitSimpleFamily.moduleFree_hom`:
  the members have one-dimensional endomorphisms and no morphisms between each other, and every Hom
  module is finite and free;
* `TauCeti.IsSplitSimpleFamily.eq_of_iso`: isomorphic members have the same index;
* `TauCeti.IsSplitSimpleFamily.finrank_end_eq_one_iff` and
  `TauCeti.IsSplitSimpleFamily.existsUnique_nonempty_iso`: an object has endomorphisms of rank one
  if and only if it is isomorphic to exactly one member, and so for scalar endomorphisms;
* `TauCeti.IsSplitSimpleFamily.exists_equiv_nonempty_iso`: any two split simple families are related
  by a bijection of their index types;
* `TauCeti.IsSplitSimpleFamily.directSumTensorEquiv`: morphisms into the image of an object under
  a linear functor, with inverse `TauCeti.IsSplitSimpleFamily.directSumTensorEquiv_symm_apply`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.8, for the
  pairing over a field
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

universe w v u

namespace TauCeti

section Pairing

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {S : C} (hS : Function.Bijective (algebraMap R (End S)))

/-- The composition pairing between morphisms out of and into an object `S` with scalar
endomorphisms: `homPairingOfBijective hS X f g` is the scalar `c` with `f ≫ g = c • 𝟙 S`. -/
def homPairingOfBijective (X : C) : (S ⟶ X) →ₗ[R] (X ⟶ S) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun f g ↦ (AlgEquiv.ofBijective (Algebra.ofId R (End S)) hS).symm (End.of (f ≫ g)))
    (fun f f' g ↦ by simp) (fun c f g ↦ by simp) (fun f g g' ↦ by simp) (fun c f g ↦ by simp)

variable {hS} {X : C}

/-- The composite of a morphism out of `S` with a morphism back is the scalar given by the
composition pairing. -/
@[simp]
theorem homPairingOfBijective_smul_id (f : S ⟶ X) (g : X ⟶ S) :
    homPairingOfBijective hS X f g • 𝟙 S = f ≫ g := by
  have h : algebraMap R (End S) (homPairingOfBijective hS X f g) = End.of (f ≫ g) :=
    (AlgEquiv.ofBijective (Algebra.ofId R (End S)) hS).apply_symm_apply (End.of (f ≫ g))
  simpa using congrArg End.asHom h

/-- The composition pairing takes the value `c` exactly when the composite is `c • 𝟙 S`. -/
theorem homPairingOfBijective_eq_iff (f : S ⟶ X) (g : X ⟶ S) (c : R) :
    homPairingOfBijective hS X f g = c ↔ f ≫ g = c • 𝟙 S := by
  rw [← homPairingOfBijective_smul_id (hS := hS)]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ hS.injective (End.ext ?_)⟩
  rw [End.algebraMap_asHom (R := R), End.algebraMap_asHom (R := R), h]

/-- A morphism between the two objects can be moved across the composition pairing. -/
theorem homPairingOfBijective_comp (f : S ⟶ X) {Y : C} (h : X ⟶ Y) (g : Y ⟶ S) :
    homPairingOfBijective hS Y (f ≫ h) g = homPairingOfBijective hS X f (h ≫ g) := by
  rw [homPairingOfBijective_eq_iff, homPairingOfBijective_smul_id, Category.assoc]

end Pairing

end TauCeti

namespace Module.Basis

open TauCeti

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {S X : C} {κ : Type*} [DecidableEq κ] (b : Basis κ R (S ⟶ X))
  {c : κ → (X ⟶ S)}

/-- Composing with a family dual to a basis `b` of `S ⟶ X` extracts the coordinates in `b`. -/
theorem comp_eq_repr_smul_id (hc : ∀ j k, b j ≫ c k = if j = k then 𝟙 S else 0) (f : S ⟶ X)
    (k : κ) : f ≫ c k = b.repr f k • 𝟙 S := by
  conv_lhs => rw [← b.linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp]
  simp only [Linear.smul_comp, hc, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

/-- Pairing with a family dual to a basis `b` of `S ⟶ X` computes the coordinates in `b`. -/
theorem homPairingOfBijective_eq_repr
    {hS : Function.Bijective (algebraMap R (CategoryTheory.End S))}
    (hc : ∀ j k, b j ≫ c k = if j = k then 𝟙 S else 0) (f : S ⟶ X) (k : κ) :
    homPairingOfBijective hS X f (c k) = b.repr f k := by
  rw [homPairingOfBijective_eq_iff, b.comp_eq_repr_smul_id hc]

section Naturality

variable {hS : Function.Bijective (algebraMap R (CategoryTheory.End S))}
  (hp : (homPairingOfBijective hS X).IsPerfPair)
include hp

/-- **Coordinates in a dual family.** When the composition pairing of `S` and `X` is perfect and
`c` is dual to a basis `b` of `S ⟶ X`, every morphism `g : X ⟶ S` is the combination of the
`c k` with coefficients its pairings with the `b k`. -/
theorem sum_homPairingOfBijective_smul_eq [Fintype κ]
    (hc : ∀ j k, b j ≫ c k = if j = k then 𝟙 S else 0) (g : X ⟶ S) :
    ∑ k, homPairingOfBijective hS X (b k) g • c k = g := by
  refine (LinearMap.IsPerfPair.bijective_right (homPairingOfBijective hS X)).injective
    (LinearMap.ext fun f ↦ ?_)
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  conv_rhs => rw [← b.sum_repr f]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    b.homPairingOfBijective_eq_repr hc, mul_comm]

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- **Naturality of the canonical element.** Let the composition pairing of `S` and `X` be
perfect, `c` be dual to a basis `b` of `S ⟶ X`, and `c'` be dual to a basis `b'` of `S ⟶ X'`.
Then the element `∑ k, c k ⊗ b k` of `(X ⟶ S) ⊗ (S ⟶ X)` is natural in `X`: for `h : X ⟶ X'`
and any bilinear map `β`, moving `h` from `b` onto `c'` does not change the sum. -/
theorem sum_dual_comp [Fintype κ] (hc : ∀ j k, b j ≫ c k = if j = k then 𝟙 S else 0)
    {X' : C} {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (b' : Basis κ' R (S ⟶ X'))
    {c' : κ' → (X' ⟶ S)} (hc' : ∀ j k, b' j ≫ c' k = if j = k then 𝟙 S else 0) (h : X ⟶ X')
    (β : (X ⟶ S) →ₗ[R] (S ⟶ X') →ₗ[R] M) :
    ∑ k, β (c k) (b k ≫ h) = ∑ l, β (h ≫ c' l) (b' l) := by
  -- Expand `b k ≫ h` in the basis `b'` and `h ≫ c' l` in the family `c`; both sides become
  -- `∑ k, ∑ l, r k l • β (c k) (b' l)`, with `r k l` the pairing of `b k ≫ h` with `c' l`.
  conv_lhs => enter [2, k]; rw [← b'.sum_repr (b k ≫ h)]
  conv_rhs => enter [2, l]; rw [← b.sum_homPairingOfBijective_smul_eq hp hc (h ≫ c' l)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← homPairingOfBijective_comp, b'.homPairingOfBijective_eq_repr hc']
  exact Finset.sum_comm

/-- **The canonical element does not depend on the basis.** When the composition pairing of `S`
and `X` is perfect, `∑ k, c k ⊗ b k` is the same for any basis `b` of `S ⟶ X` and family `c` dual
to it, read through any bilinear map `β`. -/
theorem sum_dual_eq [Fintype κ] (hc : ∀ j k, b j ≫ c k = if j = k then 𝟙 S else 0)
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (b' : Basis κ' R (S ⟶ X)) {c' : κ' → (X ⟶ S)}
    (hc' : ∀ j k, b' j ≫ c' k = if j = k then 𝟙 S else 0)
    (β : (X ⟶ S) →ₗ[R] (S ⟶ X) →ₗ[R] M) :
    ∑ k, β (c k) (b k) = ∑ l, β (c' l) (b' l) := by
  simpa using b.sum_dual_comp hp hc b' hc' (𝟙 X) β

end Naturality

end Module.Basis

namespace TauCeti

/-- A **split simple family** `S : ι → C` in an `R`-linear category with finite biproducts: each
`S i` has scalar endomorphisms, the family is hom-orthogonal, and every object is isomorphic to a
finite biproduct of members of the family. No finiteness of `ι` is assumed. -/
structure IsSplitSimpleFamily (R : Type w) [CommSemiring R] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] [HasFiniteBiproducts C] {ι : Type*} (S : ι → C) : Prop where
  /-- Each member of the family has endomorphisms the scalars `R`. -/
  bijective_algebraMap (i : ι) : Function.Bijective (algebraMap R (End (S i)))
  /-- There are no nonzero morphisms between distinct members of the family. -/
  homOrthogonal : HomOrthogonal S
  /-- Every object is a finite biproduct of members of the family. -/
  exists_iso_biproduct (X : C) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → ι), Nonempty (X ≅ ⨁ fun k ↦ S (f k))

namespace IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

/-- A pointwise isomorphism of families preserves scalar endomorphisms, hom orthogonality,
and the finite biproduct decompositions of every object. -/
theorem of_iso {T : ι → C} (e : ∀ i, S i ≅ T i) : IsSplitSimpleFamily R T where
  bijective_algebraMap i := by
    let l := (End.linearEquiv (R := R) (X := S i)).trans
      ((Linear.homCongr R (e i) (e i)).trans
        (End.linearEquiv (R := R) (X := T i)).symm)
    have hl (r : R) : l (algebraMap R (End (S i)) r) = algebraMap R (End (T i)) r := by
      apply End.ext
      simp [l, Linear.homCongr_apply, End.algebraMap_asHom]
    simpa only [Function.comp_def, hl] using
      l.bijective.comp (hS.bijective_algebraMap i)
  homOrthogonal := by
    intro i j hij
    refine ⟨fun f g ↦ ?_⟩
    apply (Linear.homCongr R (e i) (e j)).symm.injective
    exact (hS.homOrthogonal hij).elim _ _
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨d⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, f, ⟨d ≪≫ biproduct.mapIso (fun k ↦ e (f k))⟩⟩

/-- A split simple family stays one after relabeling its index type by a bijection. -/
theorem comp_equiv {κ : Type*} (e : κ ≃ ι) : IsSplitSimpleFamily R fun k ↦ S (e k) where
  bijective_algebraMap k := hS.bijective_algebraMap (e k)
  homOrthogonal _ _ h := hS.homOrthogonal (e.injective.ne h)
  exists_iso_biproduct X := by
    obtain ⟨K, _, f, ⟨d⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨K, inferInstance, fun k ↦ e.symm (f k),
      ⟨d ≪≫ biproduct.mapIso fun k ↦ eqToIso (congrArg S (e.apply_symm_apply (f k)).symm)⟩⟩

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] [HasFiniteBiproducts D]

/-- The image of a split simple family under a full, faithful, essentially surjective
`R`-linear functor is again a split simple family. -/
theorem map (H : C ⥤ D) [H.Linear R] [H.Full] [H.Faithful] [H.EssSurj] :
    IsSplitSimpleFamily R (fun i ↦ H.obj (S i)) := by
  let : H.IsEquivalence := {}
  let : H.Additive := Functor.additive_of_preserves_binary_products H
  refine { bijective_algebraMap := ?_, homOrthogonal := ?_, exists_iso_biproduct := ?_ }
  · intro i
    have h : algebraMap R (End (H.obj (S i))) =
        H.mapEndAlgHom R (S i) ∘ algebraMap R (End (S i)) :=
      funext fun r ↦ ((H.mapEndAlgHom R (S i)).commutes r).symm
    rw [h]
    exact ((H.mapEndAlgHom_bijective_iff R (S i)).2
      ⟨H.map_injective, H.map_surjective⟩).comp (hS.bijective_algebraMap i)
  · intro i j hij
    have := hS.homOrthogonal hij
    exact (H.map_surjective (X := S i) (Y := S j)).subsingleton
  · intro Y
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct (H.objPreimage Y)
    exact ⟨κ, inferInstance, f, ⟨(H.objObjPreimageIso Y).symm ≪≫
      H.mapIso e ≪≫ H.mapBiproduct (fun k ↦ S (f k))⟩⟩

/-- Morphisms out of an object are determined by their composites with the morphisms into it
from members of the family. -/
theorem hom_ext {X Y : C} {g g' : X ⟶ Y} (h : ∀ i (f : S i ⟶ X), f ≫ g = f ≫ g') : g = g' := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  rw [← cancel_epi e.inv]
  exact biproduct.hom_ext' _ _ fun k ↦ by
    simpa using h (f k) (biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv)

/-- The identity of every object is a finite sum of composites `p k ≫ q k` factoring through
members of the family. -/
theorem exists_sum_comp_eq_id (X : C) :
    ∃ (K : Type) (_ : Fintype K) (f : K → ι) (p : ∀ k, X ⟶ S (f k)) (q : ∀ k, S (f k) ⟶ X),
      ∑ k, p k ≫ q k = 𝟙 X := by
  obtain ⟨K, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  refine ⟨K, inferInstance, f, fun k ↦ e.hom ≫ biproduct.π (fun k ↦ S (f k)) k,
    fun k ↦ biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv, ?_⟩
  calc ∑ k, (e.hom ≫ biproduct.π (fun k ↦ S (f k)) k) ≫ biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv
      = e.hom ≫ (∑ k, biproduct.π (fun k ↦ S (f k)) k ≫ biproduct.ι (fun k ↦ S (f k)) k) ≫
          e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]

/-- Natural transformations out of an additive functor are equal if they agree on the members of a
split simple family. -/
theorem natTrans_ext {D : Type*} [Category* D] [Preadditive D] {F G : C ⥤ D} [F.Additive]
    {α β : F ⟶ G} (h : ∀ i, α.app (S i) = β.app (S i)) : α = β := by
  ext X
  obtain ⟨K, _, f, p, q, hpq⟩ := hS.exists_sum_comp_eq_id X
  exact F.hom_ext_of_sum_comp_eq_id hpq fun k ↦ by rw [α.naturality, β.naturality, h]

/-- Let `ε : F.obj X ⟶ Y` for an additive functor `F`. If `g ↦ F.map g ≫ ε` is bijective on the
morphisms to `X` from every member of a split simple family, then it is bijective on the morphisms
to `X` from every object, so `X` represents the morphisms from the values of `F` to `Y`. -/
theorem bijective_map_comp {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X : C} {Y : D} (ε : F.obj X ⟶ Y)
    (hε : ∀ i, Function.Bijective fun g : S i ⟶ X ↦ F.map g ≫ ε) (Z : C) :
    Function.Bijective fun g : Z ⟶ X ↦ F.map g ≫ ε := by
  obtain ⟨K, _, f, p, q, hpq⟩ := hS.exists_sum_comp_eq_id Z
  exact F.bijective_map_comp_of_sum_comp_eq_id hpq ε fun k ↦ hε (f k)

/-- A morphism that induces bijections on the morphisms from the members of a split simple family is
an isomorphism. For the dual criterion, on morphisms to the members of a family, see
`CategoryTheory.Preadditive.isIso_of_bijective_comp_of_sum_comp_eq_id`. -/
theorem isIso_of_bijective_comp {X Y : C} (f : X ⟶ Y)
    (hf : ∀ i, Function.Bijective fun g : S i ⟶ X ↦ g ≫ f) : IsIso f :=
  isIso_of_yoneda_map_bijective f (hS.bijective_map_comp (𝟭 C) f hf)

/-- Over a nontrivial semiring the members of the family are nonzero: the identity of `S i` is
the image of `1` under the injective structure map. -/
theorem id_ne_zero [Nontrivial R] (i : ι) : 𝟙 (S i) ≠ 0 := fun h ↦
  one_ne_zero <| (hS.bijective_algebraMap i).1 <| End.ext <| by simp [h]

/-- Over a nontrivial semiring, isomorphic members of the family have the same index. -/
theorem eq_of_iso [Nontrivial R] {i j : ι} (e : S i ≅ S j) : i = j := by
  by_contra hij
  exact hS.id_ne_zero i (by rw [← e.hom_inv_id, hS.homOrthogonal.eq_zero hij e.hom, zero_comp])

/-- The summands isomorphic to `S i` in a decomposition of `X`: morphisms `u k : S i ⟶ X` and
`v k : X ⟶ S i` with `u k ≫ v l = δ k l • 𝟙`, such that `∑ k, v k ≫ u k` acts as the identity on
morphisms from `S i` and on morphisms to `S i`. -/
private theorem exists_summands (i : ι) (X : C) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (u : K → (S i ⟶ X)) (v : K → (X ⟶ S i)),
      (∀ k l, u k ≫ v l = if k = l then 𝟙 (S i) else 0) ∧
      (∀ f : S i ⟶ X, f ≫ ∑ k, v k ≫ u k = f) ∧ (∀ g : X ⟶ S i, (∑ k, v k ≫ u k) ≫ g = g) := by
  classical
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  -- `T k` is the idempotent of `X` projecting onto its `k`-th summand; the summands with
  -- `f k = i` are the copies of `S i`, and the others receive no morphism from `S i`.
  let T : κ → (X ⟶ X) := fun k ↦
    e.hom ≫ biproduct.π (fun k ↦ S (f k)) k ≫ biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv
  have hT : ∑ k, T k = 𝟙 X := calc
    ∑ k, T k = e.hom ≫ (∑ k, biproduct.π (fun k ↦ S (f k)) k ≫
        biproduct.ι (fun k ↦ S (f k)) k) ≫ e.inv := by
      simp only [T, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 X := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]
  have hsum : ∑ k : {k // f k = i},
      (e.hom ≫ biproduct.π (fun k ↦ S (f k)) k.val ≫ eqToHom (congrArg S k.property)) ≫
        (eqToHom (congrArg S k.property.symm) ≫ biproduct.ι (fun k ↦ S (f k)) k.val ≫ e.inv) =
      ∑ k ∈ Finset.univ.filter (f · = i), T k := by
    rw [Finset.sum_subtype (p := (f · = i)) _ (by simp) T]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [T]
  refine ⟨{k // f k = i}, inferInstance, inferInstance,
    fun k ↦ eqToHom (congrArg S k.property.symm) ≫ biproduct.ι (fun k ↦ S (f k)) k.val ≫ e.inv,
    fun k ↦ e.hom ≫ biproduct.π (fun k ↦ S (f k)) k.val ≫ eqToHom (congrArg S k.property), ?_, ?_,
        ?_⟩
  · rintro ⟨k, hk⟩ ⟨l, hl⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_assoc]
    by_cases h : k = l
    · subst h
      simp
    · simp [h]
  · intro g
    rw [hsum, Preadditive.comp_sum, Finset.sum_filter_of_ne, ← Preadditive.comp_sum, hT,
      Category.comp_id]
    intro k _ hk
    by_contra hki
    have h0 := hS.homOrthogonal.eq_zero (Ne.symm hki) (g ≫ e.hom ≫ biproduct.π (fun k ↦ S (f k)) k)
    exact hk (by simp [T, reassoc_of% h0])
  · intro g
    rw [hsum, Preadditive.sum_comp, Finset.sum_filter_of_ne, ← Preadditive.sum_comp, hT,
      Category.id_comp]
    intro k _ hk
    by_contra hki
    exact hk (by
      simp [T, hS.homOrthogonal.eq_zero hki (biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv ≫ g)])

/-- **Dual bases.** For a member `S i` and any object `X`, the modules `S i ⟶ X` and `X ⟶ S i`
have bases indexed by the same finite type, dual to each other under composition. -/
theorem exists_dual_bases (i : ι) (X : C) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (u : Basis K R (S i ⟶ X))
      (v : Basis K R (X ⟶ S i)), ∀ k l, u k ≫ v l = if k = l then 𝟙 (S i) else 0 := by
  obtain ⟨K, _, _, u, v, huv, hu, hv⟩ := hS.exists_summands i X
  let p := homPairingOfBijective (hS.bijective_algebraMap i) X
  have hp : ∀ k l, p (u k) (v l) = if k = l then 1 else 0 := fun k l ↦ by
    rw [homPairingOfBijective_eq_iff, huv]
    split_ifs <;> simp
  have hdu : DualBases u fun k ↦ p.flip (v k) :=
    { eval_same k := by simp [hp]
      eval_of_ne k l hkl := by simp [hp, Ne.symm hkl]
      total {f₁ f₂} h := by
        rw [← hu f₁, ← hu f₂, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Category.assoc, ← Category.assoc,
          ← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap i),
          ← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap i)]
        exact congrArg (fun x : R ↦ (x • 𝟙 (S i)) ≫ u k) (h k) }
  have hdv : DualBases v fun k ↦ p (u k) :=
    { eval_same k := by simp [hp]
      eval_of_ne k l hkl := by simp [hp, hkl]
      total {g₁ g₂} h := by
        rw [← hv g₁, ← hv g₂, Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Category.assoc, Category.assoc,
          ← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap i),
          ← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap i)]
        exact congrArg (fun x : R ↦ v k ≫ (x • 𝟙 (S i))) (h k) }
  exact ⟨K, inferInstance, inferInstance, hdu.basis, hdv.basis, by simpa using huv⟩

/-- **The Hom modules out of a member are free of finite rank.** -/
theorem free_finite_hom (i : ι) (X : C) :
    Module.Free R (S i ⟶ X) ∧ Module.Finite R (S i ⟶ X) := by
  obtain ⟨K, _, _, u, -, -⟩ := hS.exists_dual_bases i X
  exact ⟨.of_basis u, .of_basis u⟩

/-- **The Hom modules into a member are free of finite rank.** -/
theorem free_finite_homTo (i : ι) (X : C) :
    Module.Free R (X ⟶ S i) ∧ Module.Finite R (X ⟶ S i) := by
  obtain ⟨K, _, _, -, v, -⟩ := hS.exists_dual_bases i X
  exact ⟨.of_basis v, .of_basis v⟩

/-- **The composition pairing of a member of a split simple family is perfect.** -/
theorem isPerfPair_homPairingOfBijective (i : ι) (X : C) :
    (homPairingOfBijective (hS.bijective_algebraMap i) X).IsPerfPair := by
  obtain ⟨K, _, _, u, v, huv⟩ := hS.exists_dual_bases i X
  refine u.isPerfPair_of_apply_eq_ite v _ (Equiv.refl K) fun k l ↦ ?_
  rw [homPairingOfBijective_eq_iff, huv, Equiv.refl_apply]
  split_ifs <;> simp_all

/-- **Dual bases.** Every basis of `S i ⟶ X` has a dual basis of `X ⟶ S i` under composition. -/
theorem exists_homDual (i : ι) (X : C) {κ : Type*} [Finite κ] [DecidableEq κ]
    (b : Basis κ R (S i ⟶ X)) :
    ∃ c : Basis κ R (X ⟶ S i), ∀ j k, b j ≫ c k = if j = k then 𝟙 (S i) else 0 := by
  have := hS.isPerfPair_homPairingOfBijective i X
  set p := homPairingOfBijective (hS.bijective_algebraMap i) X
  refine ⟨b.dualBasis.map p.flip.toPerfPair.symm, fun j k ↦ ?_⟩
  rw [← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap i), Basis.map_apply,
    LinearMap.apply_toPerfPair_flip, Basis.dualBasis_apply_self]
  split_ifs <;> simp_all

/-- Every basis of `X ⟶ S i` has a dual basis of `S i ⟶ X` under composition. -/
theorem exists_homToDual (i : ι) (X : C) {κ : Type*} [Finite κ] [DecidableEq κ]
    (c : Basis κ R (X ⟶ S i)) :
    ∃ b : Basis κ R (S i ⟶ X), ∀ j k, b j ≫ c k = if j = k then 𝟙 (S i) else 0 := by
  have := hS.isPerfPair_homPairingOfBijective i X
  set p := homPairingOfBijective (hS.bijective_algebraMap i) X
  refine ⟨p.leftDualBasis c, fun j k ↦ ?_⟩
  rw [← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap i), p.apply_leftDualBasis c]
  simp [eq_comm]

/-- Morphisms out of a member `S i` are determined by their composites with a basis of the
morphisms to `S i`. -/
theorem hom_ext_of_basis {i : ι} {X : C} {κ : Type*} (c : Basis κ R (X ⟶ S i)) {f f' : S i ⟶ X}
    (h : ∀ k, f ≫ c k = f' ≫ c k) : f = f' := by
  have := hS.isPerfPair_homPairingOfBijective i X
  refine (homPairingOfBijective (hS.bijective_algebraMap i) X).toPerfPair.injective
    (c.ext fun k ↦ ?_)
  rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply, homPairingOfBijective_eq_iff,
    homPairingOfBijective_smul_id, h]

/-- Morphisms into a member `S i` are determined by their composites with the morphisms from
`S i`. -/
theorem homTo_ext (i : ι) {X : C} {g g' : X ⟶ S i} (h : ∀ f : S i ⟶ X, f ≫ g = f ≫ g') :
    g = g' := by
  refine hS.hom_ext fun j f ↦ ?_
  by_cases hij : j = i
  · subst hij
    exact h f
  · rw [hS.homOrthogonal.eq_zero hij (f ≫ g), hS.homOrthogonal.eq_zero hij (f ≫ g')]

/-- An object receives nonzero morphisms from only finitely many members of the family: those
occurring in a decomposition of it as a finite biproduct. -/
theorem exists_finset_hom_eq_zero (X : C) : ∃ s : Finset ι, ∀ j ∉ s, ∀ g : S j ⟶ X, g = 0 := by
  classical
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  refine ⟨Finset.univ.image f, fun j hj g ↦ ?_⟩
  rw [← cancel_mono e.hom]
  refine biproduct.hom_ext _ _ fun k ↦ ?_
  rw [zero_comp, zero_comp, Category.assoc]
  exact hS.homOrthogonal.eq_zero (fun h ↦ hj (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h.symm⟩)) _

/-- **The completeness relation.** Let `s` be a finite set of indices outside of which `X`
receives no nonzero morphism from the family. Choose for every `i` a basis `b i` of `S i ⟶ X` and
a family `c i` dual to it. Then the identity of `X` is the sum over `i ∈ s` of the composites
`c i j ≫ b i j`. -/
theorem sum_sum_comp_eq_id (X : C) (s : Finset ι) (hs : ∀ j ∉ s, ∀ g : S j ⟶ X, g = 0)
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Basis (κ i) R (S i ⟶ X)) (c : ∀ i, κ i → (X ⟶ S i))
    (hc : ∀ i j k, b i j ≫ c i k = if j = k then 𝟙 (S i) else 0) :
    ∑ i ∈ s, ∑ j, c i j ≫ b i j = 𝟙 X := by
  classical
  refine hS.hom_ext fun i f ↦ ?_
  by_cases hi : i ∈ s
  · rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi, Category.comp_id]
    · conv_rhs => rw [← (b i).sum_repr f]
      simp [Preadditive.comp_sum, ← Category.assoc, (b i).comp_eq_repr_smul_id (hc i)]
    · intro j _ hji
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Category.assoc, hS.homOrthogonal.eq_zero (Ne.symm hji) (f ≫ c j k), zero_comp]
  · rw [hs i hi f, zero_comp, zero_comp]

/-- The endomorphisms of a member of a split simple family form a free module of rank one. -/
theorem finrank_hom_self [StrongRankCondition R] (i : ι) :
    Module.finrank R (S i ⟶ S i) = 1 := by
  rw [← (End.linearEquiv (R := R)).finrank_eq,
    ← (LinearEquiv.ofBijective (Algebra.linearMap R (End (S i)))
      (hS.bijective_algebraMap i)).finrank_eq, Module.finrank_self]

/-- Over a nontrivial semiring, morphisms between distinct members of a split simple family form
the zero module. -/
theorem finrank_hom_of_ne [Nontrivial R] {i j : ι} (hij : i ≠ j) :
    Module.finrank R (S i ⟶ S j) = 0 :=
  have : Subsingleton (S i ⟶ S j) := hS.homOrthogonal hij
  Module.finrank_zero_of_subsingleton

/-- The endomorphisms of an object have rank `1` if and only if the object is isomorphic to exactly
one member of the split simple family. -/
theorem finrank_end_eq_one_iff [StrongRankCondition R] {X : C} :
    Module.finrank R (X ⟶ X) = 1 ↔ ∃! i, Nonempty (X ≅ S i) := by
  classical
  refine ⟨fun hX ↦ ?_, fun ⟨i, ⟨e⟩, _⟩ ↦ ?_⟩
  swap
  · rw [(Linear.homCongr R e e).finrank_eq, hS.finrank_hom_self i]
  obtain ⟨κ, _, f, ⟨d⟩⟩ := hS.exists_iso_biproduct X
  have hfree (k : κ) (Y : C) := (hS.free_finite_hom (f k) Y).1
  have hfin (k : κ) (Y : C) := (hS.free_finite_hom (f k) Y).2
  have hrank : ∑ k, ∑ l, finrank R (S (f k) ⟶ S (f l)) = 1 := by
    rw [← hX, (Linear.homCongr R d d).finrank_eq, finrank_hom_biproduct]
    exact Finset.sum_congr rfl fun k _ ↦ (finrank_homTo_biproduct ..).symm
  -- Each summand contributes at least `1` to the rank, so there is exactly one.
  obtain ⟨k₀, hk₀⟩ := Fintype.exists_eq_ite_of_sum_eq_one hrank
  let _ : Unique κ := ⟨⟨k₀⟩, fun k ↦ by
    by_contra hk
    have hrow := Finset.sum_eq_zero_iff.1 ((hk₀ k).trans (ite_eq_right hk)) k (Finset.mem_univ k)
    exact one_ne_zero ((hS.finrank_hom_self (f k)).symm.trans hrow)⟩
  let e : X ≅ S (f default) := d ≪≫ biproductUniqueIso _
  exact ⟨f default, ⟨e⟩, fun j ⟨e'⟩ ↦ hS.eq_of_iso (e'.symm ≪≫ e)⟩

/-- **Objects with scalar endomorphisms are members of the family.** An object whose endomorphisms
are the scalars `R` is isomorphic to exactly one member of the split simple family. -/
theorem existsUnique_nonempty_iso [StrongRankCondition R] {X : C}
    (hX : Function.Bijective (algebraMap R (End X))) : ∃! i, Nonempty (X ≅ S i) := by
  rw [← hS.finrank_end_eq_one_iff, ← (End.linearEquiv (R := R)).finrank_eq]
  exact Module.finrank_of_bijective_algebraMap hX

/-- **Split simple families are unique.** Two split simple families of a category are related by a
bijection of their index types, with isomorphic corresponding members. -/
theorem exists_equiv_nonempty_iso [StrongRankCondition R] {κ : Type*} {T : κ → C}
    (hT : IsSplitSimpleFamily R T) : ∃ e : ι ≃ κ, ∀ i, Nonempty (S i ≅ T (e i)) := by
  choose s hs _ using fun i ↦ hT.existsUnique_nonempty_iso (hS.bijective_algebraMap i)
  choose t ht _ using fun k ↦ hS.existsUnique_nonempty_iso (hT.bijective_algebraMap k)
  exact ⟨⟨s, t, fun i ↦ hS.eq_of_iso ((hs i).some ≪≫ (ht (s i)).some).symm,
    fun k ↦ hT.eq_of_iso ((ht k).some ≪≫ (hs (t k)).some).symm⟩, hs⟩

/-- **The Hom modules are finite.** -/
theorem moduleFinite_hom (X Y : C) : Module.Finite R (X ⟶ Y) := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  have (a : κ) := (hS.free_finite_hom (f a) Y).2
  exact .equiv (Linear.homCongr R e (Iso.refl Y)).symm

/-- **The Hom modules are free.** -/
theorem moduleFree_hom (X Y : C) : Module.Free R (X ⟶ Y) := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  have (a : κ) := (hS.free_finite_hom (f a) Y).1
  exact .of_equiv (Linear.homCongr R e (Iso.refl Y)).symm

section DirectSum

open DirectSum TensorProduct

variable [DecidableEq ι] {D : Type*} [Category* D] [Preadditive D] [Linear R D]
variable (F : C ⥤ D) [F.Additive] [F.Linear R] (T : D) (B : C)

omit hS [HasFiniteBiproducts C] in
variable (R) in
/-- The map `⨁ i, (S i ⟶ B) ⊗ (T ⟶ F.obj (S i)) → (T ⟶ F.obj B)`, `g ⊗ h ↦ h ≫ F.map g`. -/
private def directSumTensorToHom :
    (⨁ i, (S i ⟶ B) ⊗[R] (T ⟶ F.obj (S i))) →ₗ[R] (T ⟶ F.obj B) :=
  toModule R ι (T ⟶ F.obj B) fun i ↦ TensorProduct.lift <|
    (Linear.comp T (F.obj (S i)) (F.obj B) :
      (T ⟶ F.obj (S i)) →ₗ[R] (F.obj (S i) ⟶ F.obj B) →ₗ[R] (T ⟶ F.obj B)).flip ∘ₗ
      F.mapLinearMap R

omit hS [HasFiniteBiproducts C] in
private theorem directSumTensorToHom_of (i : ι) (g : S i ⟶ B) (h : T ⟶ F.obj (S i)) :
    directSumTensorToHom R F T B (of _ i (g ⊗ₜ h)) = h ≫ F.map g := by
  rw [directSumTensorToHom, ← lof_eq_of R, toModule_lof]
  simp

omit hS [HasFiniteBiproducts C] [F.Additive] [F.Linear R] in
variable (R) in
/-- The candidate inverse `t ↦ ∑ i ∈ s, ∑ j, b i j ⊗ (t ≫ F.map (c i j))`. -/
private def homToDirectSumTensor (s : Finset ι) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, κ i → (S i ⟶ B)) (c : ∀ i, κ i → (B ⟶ S i)) :
    (T ⟶ F.obj B) →ₗ[R] ⨁ i, (S i ⟶ B) ⊗[R] (T ⟶ F.obj (S i)) :=
  ∑ i ∈ s, ∑ j, lof R ι (fun i ↦ (S i ⟶ B) ⊗[R] (T ⟶ F.obj (S i))) i ∘ₗ
    TensorProduct.mk R _ _ (b i j) ∘ₗ Linear.rightComp R T (F.map (c i j))

omit hS [HasFiniteBiproducts C] [F.Additive] [F.Linear R] in
private theorem homToDirectSumTensor_apply (s : Finset ι) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, κ i → (S i ⟶ B)) (c : ∀ i, κ i → (B ⟶ S i)) (t : T ⟶ F.obj B) :
    homToDirectSumTensor R F T B s b c t =
      ∑ i ∈ s, ∑ j, of _ i (b i j ⊗ₜ (t ≫ F.map (c i j))) := by
  simp [homToDirectSumTensor, LinearMap.sum_apply, lof_eq_of]

/-- The completeness relation, read through `F`: every `t : T ⟶ F.obj B` is recovered from its
components `t ≫ F.map (c i j)`. -/
private theorem directSumTensorToHom_homToDirectSumTensor (s : Finset ι)
    (hs : ∀ j ∉ s, ∀ g : S j ⟶ B, g = 0) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : ∀ i, Basis (κ i) R (S i ⟶ B)) (c : ∀ i, κ i → (B ⟶ S i))
    (hc : ∀ i j k, b i j ≫ c i k = if j = k then 𝟙 (S i) else 0) (t : T ⟶ F.obj B) :
    directSumTensorToHom R F T B (homToDirectSumTensor R F T B s (fun i ↦ b i) c t) = t := by
  simp only [homToDirectSumTensor_apply, map_sum, directSumTensorToHom_of, Category.assoc,
    ← F.map_comp, ← Preadditive.comp_sum, ← F.map_sum, hS.sum_sum_comp_eq_id B s hs b c hc,
    F.map_id, Category.comp_id]

/-- Decomposing `h ≫ F.map g` through the dual bases returns `g ⊗ h`. -/
private theorem homToDirectSumTensor_comp_directSumTensorToHom (s : Finset ι)
    (hs : ∀ j ∉ s, ∀ g : S j ⟶ B, g = 0) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : ∀ i, Basis (κ i) R (S i ⟶ B)) (c : ∀ i, κ i → (B ⟶ S i))
    (hc : ∀ i j k, b i j ≫ c i k = if j = k then 𝟙 (S i) else 0) :
    homToDirectSumTensor R F T B s (fun i ↦ b i) c ∘ₗ directSumTensorToHom R F T B =
      LinearMap.id := by
  refine linearMap_ext _ fun i ↦ TensorProduct.ext' fun g h ↦ ?_
  simp only [LinearMap.comp_apply, lof_eq_of, directSumTensorToHom_of, homToDirectSumTensor_apply,
    LinearMap.id_apply, Category.assoc, ← F.map_comp]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi]
    · -- `g ≫ c i j` is the scalar of the `j`-th coordinate of `g` in the basis `b i`.
      simp only [(b i).comp_eq_repr_smul_id (hc i), F.map_smul, F.map_id, Linear.comp_smul,
        Category.comp_id, tmul_smul, ← map_sum]
      simp_rw [smul_tmul', ← sum_tmul, (b i).sum_repr]
    · -- The other members receive no nonzero morphism from `S i`.
      intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hS.homOrthogonal.eq_zero (Ne.symm hi') (g ≫ c i' j), F.map_zero, Limits.comp_zero,
        tmul_zero, map_zero]
  · rw [hs i hi g]
    simp

/-- **Morphisms into the image of an object under a linear functor.** For a split simple family
`S`, an additive `R`-linear functor `F : C ⥤ D` and objects `T : D` and `B : C`, the map

`⨁ i, (S i ⟶ B) ⊗[R] (T ⟶ F.obj (S i)) → (T ⟶ F.obj B)`,  `g ⊗ h ↦ h ≫ F.map g`,

is an `R`-linear isomorphism. Its inverse is computed from dual bases by
`TauCeti.IsSplitSimpleFamily.directSumTensorEquiv_symm_apply`. -/
def directSumTensorEquiv : (⨁ i, (S i ⟶ B) ⊗[R] (T ⟶ F.obj (S i))) ≃ₗ[R] (T ⟶ F.obj B) :=
  LinearEquiv.ofBijective (directSumTensorToHom R F T B) (by
    obtain ⟨s, hs⟩ := hS.exists_finset_hom_eq_zero B
    choose κ _ _ b c hc using fun i ↦ hS.exists_dual_bases i B
    exact ⟨Function.LeftInverse.injective (g := homToDirectSumTensor R F T B s (fun i ↦ b i)
        (fun i ↦ c i)) fun x ↦ congrArg (· x)
        (homToDirectSumTensor_comp_directSumTensorToHom hS F T B s hs b (fun i ↦ c i) hc),
      Function.RightInverse.surjective
        (directSumTensorToHom_homToDirectSumTensor hS F T B s hs b (fun i ↦ c i) hc)⟩)

@[simp]
theorem directSumTensorEquiv_apply_of (i : ι) (g : S i ⟶ B) (h : T ⟶ F.obj (S i)) :
    hS.directSumTensorEquiv F T B (of _ i (g ⊗ₜ h)) = h ≫ F.map g :=
  directSumTensorToHom_of F T B i g h

/-- **The inverse through dual bases.** Let `s` be a finite set of indices outside of which `B`
receives no nonzero morphism from the family, `b i` a basis of `S i ⟶ B` and `c i` a family dual
to it. Then the inverse of `directSumTensorEquiv` sends `t : T ⟶ F.obj B` to
`∑ i ∈ s, ∑ j, b i j ⊗ (t ≫ F.map (c i j))`. -/
theorem directSumTensorEquiv_symm_apply (s : Finset ι) (hs : ∀ j ∉ s, ∀ g : S j ⟶ B, g = 0)
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Basis (κ i) R (S i ⟶ B)) (c : ∀ i, κ i → (B ⟶ S i))
    (hc : ∀ i j k, b i j ≫ c i k = if j = k then 𝟙 (S i) else 0) (t : T ⟶ F.obj B) :
    (hS.directSumTensorEquiv F T B).symm t =
      ∑ i ∈ s, ∑ j, of _ i (b i j ⊗ₜ (t ≫ F.map (c i j))) := by
  rw [LinearEquiv.symm_apply_eq, ← homToDirectSumTensor_apply F T B s (fun i ↦ b i)]
  exact (directSumTensorToHom_homToDirectSumTensor hS F T B s hs b c hc t).symm

end DirectSum

end IsSplitSimpleFamily

end TauCeti
