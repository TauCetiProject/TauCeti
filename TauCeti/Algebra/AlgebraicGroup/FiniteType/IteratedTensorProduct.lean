/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.Group.Equiv.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite tensor coproducts of commutative Hopf algebras

For a finite family of affine groups of finite type, `iteratedTensorProduct` is the coordinate Hopf
algebra of their product. A morphism from this algebra is uniquely determined by its restrictions
to the factors. Over every coefficient algebra, product points are tuples of factor points.
Restriction along `includeFactor` reads the corresponding coordinate in either direction of
`iteratedTensorProductPointsMulEquiv`. The empty family represents the trivial group.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u v

namespace FinTensor

/-- The tensor product of the coordinate algebras of a finite family of affine group schemes. -/
noncomputable def tensorProduct (R : Type u) [CommRing R] :
    {n : ℕ} → (Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) → FiniteTypeCommHopfAlgCat.{u, u} R
  | 0, _ => of R R
  | n + 1, H => FiniteTypeCommHopfAlgCat.tensorProduct (H 0)
      (tensorProduct R (fun i : Fin n => H i.succ))

/-- The tensor product of an empty family has coordinate algebra the ground ring. -/
theorem tensorProduct_zero (R : Type u) [CommRing R]
    (H : Fin 0 → FiniteTypeCommHopfAlgCat.{u, u} R) :
    tensorProduct R H = of R R := by
  rfl

/-- Prepending a factor forms the binary tensor product with the remaining factors. -/
theorem tensorProduct_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → FiniteTypeCommHopfAlgCat.{u, u} R) :
    tensorProduct R H =
      FiniteTypeCommHopfAlgCat.tensorProduct (H 0) (tensorProduct R (fun j => H j.succ)) := by
  rfl

/-- The points of the iterated tensor product form the product of its factors' point groups. -/
private noncomputable def finiteProductPointsMulEquiv (R : Type u) [CommRing R]
    (A : CommAlgCat.{v} R) :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) →
      HopfAlgebra.points (R := R) (H := tensorProduct R H) A ≃*
        (∀ i, HopfAlgebra.points (R := R) (H := H i) A)
  | 0, _ => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 1
      left_inv := fun _ => WithConv.ofConv_injective (Subsingleton.elim (α := R →ₐ[R] A) _ _)
      right_inv := fun _ => funext (fun i => Fin.elim0 i)
      map_mul' := fun _ _ => funext (fun i => Fin.elim0 i) }
  | n + 1, H =>
      let T := fun i : Fin n => H i.succ
      (FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) (tensorProduct R T)).trans
        (((MulEquiv.refl _).prodCongr (finiteProductPointsMulEquiv R A T)).trans
          (Fin.consMulEquiv (fun i => HopfAlgebra.points (R := R) (H := H i) A)))

/-- The coordinate map contravariantly representing projection to factor i. -/
private noncomputable def includeFactor (R : Type u) [CommRing R] :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) → (i : Fin n) →
      H i ⟶ tensorProduct R H
  | 0, _, i => Fin.elim0 i
  | n + 1, H, i =>
    let T := fun j : Fin n => H j.succ
    Fin.cases (includeLeft (H 0) (tensorProduct R T))
      (fun j => includeFactor R T j ≫ includeRight (H 0) (tensorProduct R T)) i

private theorem includeFactor_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → FiniteTypeCommHopfAlgCat.{u, u} R) (j : Fin n) :
    includeFactor R H j.succ = includeFactor R (fun i => H i.succ) j ≫
      includeRight (H 0) (tensorProduct R (fun i => H i.succ)) := rfl

/-- The algebra morphism specified on the factors of a finite tensor product. -/
private noncomputable def finiteProductDesc (R : Type u) [CommRing R]
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) →
      ((i : Fin n) → H i ⟶ L) → (tensorProduct R H ⟶ L)
  | 0, _, _ => ofHom (Bialgebra.unitBialgHom R L)
  | n + 1, H, f => tensorProductDesc (f 0)
      (finiteProductDesc R (fun i : Fin n => H i.succ) (fun i => f i.succ))

/-- The induced morphism restricts to the prescribed morphism on every factor. -/
private theorem includeFactor_finiteProductDesc (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) {L : FiniteTypeCommHopfAlgCat.{u, u} R}
    (f : ∀ i, H i ⟶ L) (i : Fin n) : includeFactor R H i ≫ finiteProductDesc R H f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact includeLeft_tensorProductDesc _ _
    · let T := fun i : Fin n => H i.succ
      let g := finiteProductDesc R T (fun i => f i.succ)
      rw [includeFactor_succ]
      -- Give composition the binary tensor product as its middle object in the successor case.
      change (includeFactor R T j ≫ includeRight (H 0) (tensorProduct R T)) ≫
        tensorProductDesc (f 0) g = _
      rw [Category.assoc, includeRight_tensorProductDesc]
      exact ih _ _ j

/-- Two maps out of a finite tensor product agree if they agree on each factor. -/
private theorem finiteProduct_hom_ext (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) {L : FiniteTypeCommHopfAlgCat.{u, u} R}
    {f g : tensorProduct R H ⟶ L} (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) :
    f = g := by
  induction n with
  | zero =>
    apply hom_ext
    apply BialgHom.coe_toAlgHom_injective
    exact Subsingleton.elim (α := R →ₐ[R] L) _ _
  | succ n ih =>
    apply tensorProduct_hom_ext
    · exact h 0
    · apply ih
      intro j
      have hj := h j.succ
      rw [includeFactor_succ] at hj
      let T := fun i : Fin n => H i.succ
      let r := includeRight (H 0) (tensorProduct R T)
      exact (Category.assoc (includeFactor R T j) r f).symm.trans
        (hj.trans (Category.assoc (includeFactor R T j) r g))

private theorem finiteProductPointsMulEquiv_succ_apply (R : Type u) [CommRing R]
    (A : CommAlgCat.{v} R) {n : ℕ} (H : Fin (n + 1) → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := tensorProduct R H) A) :
    finiteProductPointsMulEquiv R A H p =
      let T := fun i : Fin n => H i.succ
      let q := FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) (tensorProduct R T) p
      Fin.cons q.1 (finiteProductPointsMulEquiv R A T q.2) :=
  Fin.consMulEquiv_apply _ _

/-- A product point restricts to its factor along the corresponding coordinate morphism. -/
private theorem finiteProductPointsMulEquiv_apply (R : Type u) [CommRing R] (A : CommAlgCat.{v} R)
    {n : ℕ} (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := tensorProduct R H) A) (i : Fin n) :
    finiteProductPointsMulEquiv R A H p i =
      ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let T := fun j : Fin n => H j.succ
    let B := tensorProduct R T
    let q := FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) B p
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finiteProductPointsMulEquiv_succ_apply]
      exact FiniteTypeCommHopfAlgCat.pointsMulEquiv_fst A (H 0) B p
    · rw [finiteProductPointsMulEquiv_succ_apply, includeFactor_succ]
      -- Evaluating the prepended tuple at a successor selects its tail point.
      change finiteProductPointsMulEquiv R A T q.2 j =
        ((pointsFunctor (R := R)).map (includeFactor R T j ≫ includeRight (H 0) B).op).app A p
      rw [ih T q.2 j]
      rw [op_comp, Functor.map_comp, NatTrans.comp_app]
      exact congrArg
        (fun z : HopfAlgebra.points (R := R) (H := B) A =>
          ((pointsFunctor (R := R)).map (includeFactor R T j).op).app A z)
        (FiniteTypeCommHopfAlgCat.pointsMulEquiv_snd A (H 0) B p)

end FinTensor

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι]

/-- The finite tensor product of coordinate Hopf algebras represents the product of their groups. -/
noncomputable def iteratedTensorProduct (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    FiniteTypeCommHopfAlgCat.{u, u} R :=
  FinTensor.tensorProduct R (fun j => H ((Finite.equivFin ι).symm j))

/-- A finite tensor product is computed by enumerating the indices. -/
theorem iteratedTensorProduct_def (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    iteratedTensorProduct R H =
      FinTensor.tensorProduct R (fun j => H ((Finite.equivFin ι).symm j)) := by
  rfl

/-- The coordinate inclusion of one factor into a finite tensor product. -/
noncomputable def includeFactor (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    (i : ι) → H i ⟶ iteratedTensorProduct R H :=
  Equiv.piCongrLeft (fun i => H i ⟶ iteratedTensorProduct R H) (Finite.equivFin ι).symm
    (FinTensor.includeFactor R _)

private theorem includeFactor_equivFin (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    (j : Fin (Nat.card ι)) : includeFactor R H ((Finite.equivFin ι).symm j) =
      FinTensor.includeFactor R (fun a => H ((Finite.equivFin ι).symm a)) j :=
  Equiv.piCongrLeft_apply_apply (fun i => H i ⟶ iteratedTensorProduct R H)
    (Finite.equivFin ι).symm _ j

/-- The map out of a finite tensor product determined by the maps on its factors. -/
noncomputable def iteratedTensorProductDesc (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} (f : ∀ i, H i ⟶ L) : iteratedTensorProduct R H ⟶ L :=
  FinTensor.finiteProductDesc R _ (fun j => f ((Finite.equivFin ι).symm j))

/-- Restricting the induced morphism to a factor recovers the prescribed morphism. -/
@[simp] theorem includeFactor_iteratedTensorProductDesc (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} (f : ∀ i, H i ⟶ L) (i : ι) :
    includeFactor R H i ≫ iteratedTensorProductDesc R H f = f i := by
  obtain ⟨j, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  rw [includeFactor_equivFin]
  exact FinTensor.includeFactor_finiteProductDesc R _ _ j

/-- Two maps out of a finite tensor product agree if they agree on every factor. -/
@[ext] theorem iteratedTensorProduct_hom_ext (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} {f g : iteratedTensorProduct R H ⟶ L}
    (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) : f = g := by
  apply FinTensor.finiteProduct_hom_ext R _
  intro j
  have hj := h ((Finite.equivFin ι).symm j)
  rwa [includeFactor_equivFin] at hj

/-- Evaluating a point of the represented product gives a tuple of points of its factors. -/
noncomputable def iteratedTensorProductPointsMulEquiv (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A ≃*
      (∀ i, HopfAlgebra.points (R := R) (H := H i) A) :=
  (FinTensor.finiteProductPointsMulEquiv R A _).trans
    (MulEquiv.piCongrLeft (fun i => HopfAlgebra.points (R := R) (H := H i) A)
      (Finite.equivFin ι).symm)

/-- Evaluating the tuple at one factor is restriction along the corresponding coordinate
inclusion. -/
@[simp] theorem iteratedTensorProductPointsMulEquiv_apply (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H p i =
      ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  obtain ⟨j, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  rw [includeFactor_equivFin]
  let e := (Finite.equivFin ι).symm
  let q := FinTensor.finiteProductPointsMulEquiv R A (fun j => H (e j)) p
  exact (MulEquiv.piCongrLeft_apply_apply (fun i => HopfAlgebra.points (R := R) (H := H i) A)
    e q j).trans (FinTensor.finiteProductPointsMulEquiv_apply R A _ p j)

/-- Restricting the product point built from a tuple recovers the chosen entry. -/
@[simp↓] theorem includeFactor_iteratedTensorProductPointsMulEquiv_symm (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : ∀ i, HopfAlgebra.points (R := R) (H := H i) A) (i : ι) :
    ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A
      ((iteratedTensorProductPointsMulEquiv R A H).symm p) = p i := by
  rw [← iteratedTensorProductPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Precomposition of a tuple point with a coordinate inclusion reads that factor. -/
@[simp↓] theorem mapDomain_iteratedTensorProductPointsMulEquiv_symm (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : ∀ i, HopfAlgebra.points (R := R) (H := H i) A) (i : ι) :
    BialgHom.mapDomain (toBialgHom (includeFactor R H i))
      ((iteratedTensorProductPointsMulEquiv R A H).symm p) = p i := by
  refine Eq.trans ?_ (includeFactor_iteratedTensorProductPointsMulEquiv_symm R A H p i)
  apply WithConv.ofConv_injective
  ext x
  rw [pointsFunctor_map_app_apply_apply, BialgHom.mapDomain_apply_apply, Quiver.Hom.unop_op]

end TauCeti.FiniteTypeCommHopfAlgCat
