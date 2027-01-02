/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.Group.Equiv.Pi
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite tensor coproducts of commutative Hopf algebras

For a finite family of affine group schemes, `iteratedTensorProduct` is the coordinate Hopf
algebra of their product. A morphism from this algebra is uniquely determined by its restrictions
to the factors. Over every coefficient algebra, product points are tuples of factor points.
Restriction along `includeFactor` reads the corresponding coordinate in either direction of
`iteratedTensorProductPointsMulEquiv`. On points, the morphism out of the product algebra given by
a family of morphisms is computed by `iteratedTensorProductPointsMulEquiv_symm_mapDomain`.
The points of a group that is isomorphic to the product are tuples of factor points as well, by
`piPointsEquivOfIso`.
The empty family represents the trivial group, with
`iteratedTensorProductEmptyAlgEquiv` identifying its coordinate algebra with the ground ring.
The structural theorem `iteratedTensorProduct_induction` transfers properties preserved by
binary tensor products to a family indexed by any finite type, and
`iteratedTensorProductDesc_induction` does so for properties of a morphism out of the product,
which may also depend on the list of the factors.
The constant family gives `tensorPower`, the coordinate Hopf algebra of a finite power of a group.
A homomorphism from a monoid to the points of a group gives the homomorphism
`MonoidHom.pointPower` to the points of the power.
-/

public section

open CategoryTheory TensorProduct WithConv

open TauCeti

namespace CommHopfAlgCat

universe u v w v'

namespace FinTensor

/-- The tensor product of the coordinate algebras of a finite family of affine group schemes. -/
private noncomputable def tensorProduct (R : Type u) [CommRing R] :
    {n : ℕ} → (Fin n → CommHopfAlgCat.{max u w} R) → CommHopfAlgCat.{max u w} R
  | 0, _ => of R (MonoidAlgebra R PUnit.{max (u + 1) (w + 1)})
  | n + 1, H => of R ((H 0) ⊗[R] (tensorProduct R (fun i : Fin n => H i.succ)))

/-- The empty family uses the group algebra of the trivial group to lift the ground ring
to the universe of the factors, with its canonical Hopf structure. -/
private theorem tensorProduct_zero (R : Type u) [CommRing R]
    (H : Fin 0 → CommHopfAlgCat.{max u w} R) :
    tensorProduct R H = of R (MonoidAlgebra R PUnit.{max (u + 1) (w + 1)}) :=
  (rfl)

/-- Prepending a factor forms the binary tensor product with the remaining factors. -/
private theorem tensorProduct_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → CommHopfAlgCat.{max u w} R) :
    tensorProduct R H =
      of R ((H 0) ⊗[R] (tensorProduct R (fun j => H j.succ))) :=
  (rfl)

/-- Transport the recursive tensor object to its binary presentation so all successor
equations compose over the same object. -/
private noncomputable def succIso (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → CommHopfAlgCat.{max u w} R) :
    tensorProduct.{u, w} R H ≅
      of R ((H 0) ⊗[R] (tensorProduct.{u, w} R (fun j => H j.succ))) :=
  eqToIso (tensorProduct_succ.{u, w} R H)

/-- The empty tensor product is canonically isomorphic to the ground ring as an algebra. -/
private noncomputable def tensorProductZeroAlgEquiv (R : Type u) [CommRing R]
    (H : Fin 0 → CommHopfAlgCat.{max u w} R) : tensorProduct R H ≃ₐ[R] R := by
  rw [tensorProduct_zero]
  exact MonoidAlgebra.uniqueAlgEquiv R PUnit

private theorem tensorProduct_zero_hom_ext (R : Type u) [CommRing R]
    (H : Fin 0 → CommHopfAlgCat.{max u w} R) {B : Type v} [Semiring B] [Algebra R B]
    (f g : tensorProduct R H →ₐ[R] B) : f = g := by
  let e := (tensorProductZeroAlgEquiv R H).symm
  apply (AlgHom.cancel_right (f := e.toAlgHom) e.surjective).mp
  exact Subsingleton.elim _ _

/-- The points of the iterated tensor product form the product of its factors' point groups. -/
private noncomputable def finiteProductPointsMulEquiv (R : Type u) [CommRing R]
    (A : CommAlgCat.{v} R) :
    {n : ℕ} → (H : Fin n → CommHopfAlgCat.{max u w} R) →
      HopfAlgebra.points (R := R) (H := tensorProduct R H) A ≃*
        (∀ i, HopfAlgebra.points (R := R) (H := H i) A)
  | 0, H => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 1
      left_inv := fun _ => WithConv.ofConv_injective (tensorProduct_zero_hom_ext R H _ _)
      right_inv := fun _ => funext (fun i => Fin.elim0 i)
      map_mul' := fun _ _ => funext (fun i => Fin.elim0 i) }
  | n + 1, H =>
      let T := fun i : Fin n => H i.succ
      -- Restrict along the inverse presentation before taking the two projections.
      let e := (TauCeti.CommHopfAlgCat.pointsFunctor.mapIso (succIso.{u, w} R H).symm.op).app A
      e.groupIsoToMulEquiv.trans <|
        (AffineGroup.Product.pointsMulEquiv
          (R := R) (A := A) (H₁ := H 0) (H₂ := tensorProduct R T)).trans
          (((MulEquiv.refl _).prodCongr (finiteProductPointsMulEquiv R A T)).trans
            (Fin.consMulEquiv (fun i => HopfAlgebra.points (R := R) (H := H i) A)))

/-- The coordinate map contravariantly representing projection to factor i. -/
private noncomputable def includeFactor (R : Type u) [CommRing R] :
    {n : ℕ} → (H : Fin n → CommHopfAlgCat.{max u w} R) → (i : Fin n) →
      H i ⟶ tensorProduct R H
  | 0, _, i => Fin.elim0 i
  | n + 1, H, i =>
    let T := fun j : Fin n => H j.succ
    let r := (succIso.{u, w} R H).inv
    Fin.cases (includeLeft (H 0) (tensorProduct R T) ≫ r)
      (fun j => includeFactor R T j ≫ includeRight (H 0) (tensorProduct R T) ≫ r) i

private theorem includeFactor_zero (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → CommHopfAlgCat.{max u w} R) :
    includeFactor R H 0 =
      includeLeft (H 0) (tensorProduct R (fun i => H i.succ)) ≫ (succIso.{u, w} R H).inv := by
  rfl

private theorem includeFactor_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → CommHopfAlgCat.{max u w} R) (j : Fin n) :
    includeFactor R H j.succ = includeFactor R (fun i => H i.succ) j ≫
      includeRight (H 0) (tensorProduct R (fun i => H i.succ)) ≫ (succIso.{u, w} R H).inv := by
  rfl

/-- The algebra morphism specified on the factors of a finite tensor product. -/
private noncomputable def finiteProductDesc (R : Type u) [CommRing R]
    {L : CommHopfAlgCat.{max u w} R} :
    {n : ℕ} → (H : Fin n → CommHopfAlgCat.{max u w} R) →
      ((i : Fin n) → H i ⟶ L) → (tensorProduct R H ⟶ L)
  | 0, H, _ => ofHom ((Bialgebra.unitBialgHom R L).comp
      (Bialgebra.counitBialgHom R (tensorProduct R H)))
  | n + 1, H, f => (succIso.{u, w} R H).hom ≫ tensorProductDesc (f 0)
      (finiteProductDesc R (fun i : Fin n => H i.succ) (fun i => f i.succ))

private theorem finiteProductDesc_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → CommHopfAlgCat.{max u w} R) {L : CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ L) :
    finiteProductDesc R H f = (succIso.{u, w} R H).hom ≫ tensorProductDesc (f 0)
      (finiteProductDesc R (fun i => H i.succ) (fun i => f i.succ)) := by
  rfl

/-- The induced morphism restricts to the prescribed morphism on every factor. -/
private theorem includeFactor_finiteProductDesc (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → CommHopfAlgCat.{max u w} R) {L : CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ L) (i : Fin n) : includeFactor R H i ≫ finiteProductDesc R H f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [includeFactor_zero, finiteProductDesc_succ, Category.assoc]
    · simp [includeFactor_succ, finiteProductDesc_succ, Category.assoc, ih]

/-- Two maps out of a finite tensor product agree if they agree on each factor. -/
private theorem finiteProduct_hom_ext (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → CommHopfAlgCat.{max u w} R) {L : CommHopfAlgCat.{max u w} R}
    {f g : tensorProduct R H ⟶ L} (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) :
    f = g := by
  induction n with
  | zero =>
    apply hom_ext
    apply BialgHom.coe_toAlgHom_injective
    exact tensorProduct_zero_hom_ext R H _ _
  | succ n ih =>
    apply (cancel_epi (succIso.{u, w} R H).inv).mp
    apply tensorProduct_hom_ext
    · simpa only [includeFactor_zero, Category.assoc] using h 0
    · apply ih
      intro j
      simpa only [includeFactor_succ, Category.assoc] using h j.succ

private theorem finiteProductPointsMulEquiv_succ_apply (R : Type u) [CommRing R]
    (A : CommAlgCat.{v} R) {n : ℕ} (H : Fin (n + 1) → CommHopfAlgCat.{max u w} R)
    (p : HopfAlgebra.points (R := R) (H := tensorProduct R H) A) :
    finiteProductPointsMulEquiv R A H p =
      let T := fun i : Fin n => H i.succ
      let t := (TauCeti.CommHopfAlgCat.pointsFunctor.map (succIso.{u, w} R H).inv.op).app A p
      let q := AffineGroup.Product.pointsMulEquiv
        (R := R) (A := A) (H₁ := H 0) (H₂ := tensorProduct R T) t
      Fin.cons q.1 (finiteProductPointsMulEquiv R A T q.2) := by
  rw [← TauCeti.CommHopfAlgCat.pointsFunctor_mapIso_symm_op_apply (succIso.{u, w} R H) A p]
  rw [finiteProductPointsMulEquiv]
  -- The three compositions first transport the point and split it into a pair.
  -- On applying prodCongr, the head is unchanged and the tail uses the recursive equivalence.
  exact Fin.consMulEquiv_apply _ _

/-- A product point restricts to its factor along the corresponding coordinate morphism. -/
private theorem finiteProductPointsMulEquiv_apply (R : Type u) [CommRing R] (A : CommAlgCat.{v} R)
    {n : ℕ} (H : Fin n → CommHopfAlgCat.{max u w} R)
    (p : HopfAlgebra.points (R := R) (H := tensorProduct R H) A) (i : Fin n) :
    finiteProductPointsMulEquiv R A H p i =
      ((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let T := fun j : Fin n => H j.succ
    let B := tensorProduct.{u, w} R T
    let t := (TauCeti.CommHopfAlgCat.pointsFunctor.map (succIso.{u, w} R H).inv.op).app A p
    have hq : AffineGroup.Product.pointsMulEquiv
        (R := R) (A := A) (H₁ := H 0) (H₂ := B) t =
        ((TauCeti.CommHopfAlgCat.pointsFunctor.map (includeLeft (H 0) B).op).app A t,
         (TauCeti.CommHopfAlgCat.pointsFunctor.map (includeRight (H 0) B).op).app A t) := by
      -- The underlying bialgebra maps of the two inclusions are the factor inclusions.
      rw [← TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map (includeLeft (H 0) B) A t,
        ← TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map (includeRight (H 0) B) A t]
      exact AffineGroup.Product.pointsMulEquiv_apply t
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finiteProductPointsMulEquiv_succ_apply, includeFactor_zero, Fin.cons_zero,
        TauCeti.CommHopfAlgCat.pointsFunctor_map_comp_app_apply, hq]
    · rw [finiteProductPointsMulEquiv_succ_apply, includeFactor_succ]
      simp only [Fin.cons_succ, ih, TauCeti.CommHopfAlgCat.pointsFunctor_map_comp_app_apply]
      rw [hq]

end FinTensor

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι]

/-- The finite tensor product of coordinate Hopf algebras represents the product of their groups. -/
noncomputable def iteratedTensorProduct (H : ι → CommHopfAlgCat.{max u w} R) :
    CommHopfAlgCat.{max u w} R :=
  FinTensor.tensorProduct R (fun j => H ((Finite.equivFin ι).symm j))

/-- The coordinate Hopf algebra `H^{⊗κ}` of the power `G^κ` of the affine group with coordinate
Hopf algebra `H`, for a finite type `κ`. -/
noncomputable abbrev tensorPower (H : CommHopfAlgCat.{max u w} R) (κ : Type*) [Finite κ] :
    CommHopfAlgCat.{max u w} R :=
  iteratedTensorProduct R fun _ : κ ↦ H

/-- The empty finite tensor product is canonically isomorphic to the ground ring as an algebra,
for any empty index type. -/
noncomputable def iteratedTensorProductEmptyAlgEquiv [IsEmpty ι]
    (H : ι → CommHopfAlgCat.{max u w} R) : iteratedTensorProduct R H ≃ₐ[R] R := by
  let e := (Finite.equivFin ι).symm
  haveI : IsEmpty (Fin (Nat.card ι)) := ⟨fun i => isEmptyElim (e i)⟩
  have empty (n : ℕ) [IsEmpty (Fin n)] (F : Fin n → CommHopfAlgCat.{max u w} R) :
      FinTensor.tensorProduct R F ≃ₐ[R] R := by
    cases n with
    | zero => exact FinTensor.tensorProductZeroAlgEquiv R F
    | succ n => exact isEmptyElim (0 : Fin (n + 1))
  exact empty _ (fun j => H (e j))

/-- The inverse empty-product algebra equivalence is the scalar inclusion. -/
@[simp] theorem iteratedTensorProductEmptyAlgEquiv_symm_apply [IsEmpty ι]
    (H : ι → CommHopfAlgCat.{max u w} R) (r : R) :
    (iteratedTensorProductEmptyAlgEquiv R H).symm r =
      algebraMap R (iteratedTensorProduct R H) r := by
  simpa only [Algebra.algebraMap_self_apply] using
    (iteratedTensorProductEmptyAlgEquiv R H).symm.commutes r

/-- The coordinate inclusion of one factor into a finite tensor product. -/
noncomputable def includeFactor (H : ι → CommHopfAlgCat.{max u w} R) :
    (i : ι) → H i ⟶ iteratedTensorProduct R H :=
  Equiv.piCongrLeft (fun i => H i ⟶ iteratedTensorProduct R H) (Finite.equivFin ι).symm
    (FinTensor.includeFactor R _)

private theorem includeFactor_equivFin (H : ι → CommHopfAlgCat.{max u w} R)
    (j : Fin (Nat.card ι)) : includeFactor R H ((Finite.equivFin ι).symm j) =
      FinTensor.includeFactor R (fun a => H ((Finite.equivFin ι).symm a)) j :=
  Equiv.piCongrLeft_apply_apply (fun i => H i ⟶ iteratedTensorProduct R H)
    (Finite.equivFin ι).symm _ j

/-- The map out of a finite tensor product determined by the maps on its factors. -/
noncomputable def iteratedTensorProductDesc (H : ι → CommHopfAlgCat.{max u w} R)
    {L : CommHopfAlgCat.{max u w} R} (f : ∀ i, H i ⟶ L) : iteratedTensorProduct R H ⟶ L :=
  FinTensor.finiteProductDesc R _ (fun j => f ((Finite.equivFin ι).symm j))

/-- **Induction on finite tensor products together with a morphism.** Let `f i : H i ⟶ L` be
morphisms, and let `P l X g` be a property of a list `l` of indices and a morphism `g : X ⟶ L`.
Suppose that `P [] X g` holds if `X` is equivalent to the ground ring, and that `P l Y h` implies
`P (i :: l) (H i ⊗ Y) (tensorProductDesc (f i) h)` if `i` is not in `l`. Then `P l` holds for the
morphism from the finite tensor product induced by `f`, for a list `l` which contains every index
exactly once. -/
theorem iteratedTensorProductDesc_induction (H : ι → CommHopfAlgCat.{max u w} R)
    {L : CommHopfAlgCat.{max u w} R} (f : ∀ i, H i ⟶ L)
    {P : List ι → ∀ X : CommHopfAlgCat.{max u w} R, (X ⟶ L) → Prop}
    (hnil : ∀ (X : CommHopfAlgCat.{max u w} R) (g : X ⟶ L), (X ≃ₐ[R] R) → P [] X g)
    (hcons : ∀ (i : ι) (l : List ι) (Y : CommHopfAlgCat.{max u w} R) (h : Y ⟶ L), i ∉ l →
      P l Y h → P (i :: l) (of R (H i ⊗[R] Y)) (tensorProductDesc (f i) h)) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      P l (iteratedTensorProduct R H) (iteratedTensorProductDesc R H f) := by
  have h (n : ℕ) (e : Fin n → ι) (he : Function.Injective e) :
      P (List.ofFn e) (FinTensor.tensorProduct R fun j ↦ H (e j))
        (FinTensor.finiteProductDesc R _ fun j ↦ f (e j)) := by
    induction n with
    | zero =>
      rw [List.ofFn_zero]
      exact hnil _ _ (FinTensor.tensorProductZeroAlgEquiv R _)
    | succ n ih =>
      -- The isomorphism `succIso` is the identity, since `tensorProduct_succ` holds by definition.
      have hg : FinTensor.finiteProductDesc R (fun j ↦ H (e j)) (fun j ↦ f (e j)) =
          tensorProductDesc (f (e 0)) (FinTensor.finiteProductDesc R (fun j : Fin n ↦ H (e j.succ))
            fun j ↦ f (e j.succ)) :=
        (FinTensor.finiteProductDesc_succ R _ _).trans (Category.id_comp _)
      rw [hg, List.ofFn_succ]
      refine hcons _ _ _ _ (fun h0 ↦ ?_) (ih _ (he.comp (Fin.succ_injective n)))
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp h0
      exact Fin.succ_ne_zero j (he hj)
  let e := (Finite.equivFin ι).symm
  exact ⟨List.ofFn e, List.nodup_ofFn.mpr e.injective, fun i ↦ List.mem_ofFn.mpr (e.surjective i),
    h _ e e.injective⟩

/-- A property of coordinate Hopf algebras holds on any finite tensor product if it holds
on the factors, on algebras equivalent to the ground ring, and is preserved by binary
tensor products. The induction does not require choosing an enumeration of the index type. -/
theorem iteratedTensorProduct_induction (H : ι → CommHopfAlgCat.{max u w} R)
    {P : CommHopfAlgCat.{max u w} R → Prop}
    (hzero : ∀ X : CommHopfAlgCat.{max u w} R, (X ≃ₐ[R] R) → P X)
    (htensor : ∀ X Y : CommHopfAlgCat.{max u w} R, P X → P Y → P (of R (X ⊗[R] Y)))
    (hH : ∀ i, P (H i)) : P (iteratedTensorProduct R H) := by
  obtain ⟨-, -, -, h⟩ := iteratedTensorProductDesc_induction R H (includeFactor R H)
    (P := fun _ X _ ↦ P X) (fun X _ ↦ hzero X) (fun i _ Y _ _ ↦ htensor _ Y (hH i))
  exact h

/-- A finite tensor product of commutative Hopf algebras that are projective modules is a projective
module. -/
instance projective_iteratedTensorProduct (H : ι → CommHopfAlgCat.{max u w} R)
    [∀ i, Module.Projective R (H i)] : Module.Projective R (iteratedTensorProduct R H) :=
  iteratedTensorProduct_induction R H (P := fun X ↦ Module.Projective R X)
    (fun _ e ↦ .of_equiv e.symm.toLinearEquiv) (fun _ _ _ _ ↦ inferInstance) inferInstance

/-- A finite tensor product of flat Hopf algebras is flat. -/
instance flat_iteratedTensorProduct (H : ι → CommHopfAlgCat.{max u w} R)
    [∀ i, Module.Flat R (H i)] : Module.Flat R (iteratedTensorProduct R H) :=
  iteratedTensorProduct_induction R H (P := fun X ↦ Module.Flat R X)
    (fun _ e ↦ .of_linearEquiv e.toLinearEquiv) (fun _ _ _ _ ↦ inferInstance) inferInstance

/-- Restricting the induced morphism to a factor recovers the prescribed morphism. -/
@[reassoc (attr := simp)]
theorem includeFactor_iteratedTensorProductDesc (H : ι → CommHopfAlgCat.{max u w} R)
    {L : CommHopfAlgCat.{max u w} R} (f : ∀ i, H i ⟶ L) (i : ι) :
    includeFactor R H i ≫ iteratedTensorProductDesc R H f = f i := by
  obtain ⟨j, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  rw [includeFactor_equivFin]
  exact FinTensor.includeFactor_finiteProductDesc R _ _ j

/-- Two maps out of a finite tensor product agree if they agree on every factor. -/
@[ext] theorem iteratedTensorProduct_hom_ext (H : ι → CommHopfAlgCat.{max u w} R)
    {L : CommHopfAlgCat.{max u w} R} {f g : iteratedTensorProduct R H ⟶ L}
    (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) : f = g := by
  apply FinTensor.finiteProduct_hom_ext R _
  intro j
  have hj := h ((Finite.equivFin ι).symm j)
  rwa [includeFactor_equivFin] at hj

/-- On elements, the restriction of the induced morphism to the factor `i` is `f i`. -/
@[simp]
theorem includeFactor_iteratedTensorProductDesc_apply (H : ι → CommHopfAlgCat.{max u w} R)
    {L : CommHopfAlgCat.{max u w} R} (f : ∀ i, H i ⟶ L) (i : ι) (x : H i) :
    (iteratedTensorProductDesc R H f).hom ((includeFactor R H i).hom x) = (f i).hom x :=
  DFunLike.congr_fun (congrArg (fun g : H i ⟶ L ↦ g.hom)
    (includeFactor_iteratedTensorProductDesc R H f i)) x

/-- The morphism induced by the coordinate inclusions is the identity. -/
@[simp]
theorem iteratedTensorProductDesc_includeFactor (H : ι → CommHopfAlgCat.{max u w} R) :
    iteratedTensorProductDesc R H (includeFactor R H) = 𝟙 _ :=
  iteratedTensorProduct_hom_ext R H fun i ↦ by
    rw [includeFactor_iteratedTensorProductDesc, Category.comp_id]

/-- The induced morphism, followed by `g`, is induced by the composites with `g`. -/
@[reassoc]
theorem iteratedTensorProductDesc_comp (H : ι → CommHopfAlgCat.{max u w} R)
    {L L' : CommHopfAlgCat.{max u w} R} (f : ∀ i, H i ⟶ L) (g : L ⟶ L') :
    iteratedTensorProductDesc R H f ≫ g = iteratedTensorProductDesc R H fun i ↦ f i ≫ g :=
  iteratedTensorProduct_hom_ext R H fun i ↦ by
    rw [includeFactor_iteratedTensorProductDesc_assoc, includeFactor_iteratedTensorProductDesc]

/-- The first tensor power is the Hopf algebra: the map from the first power which is the identity
on the factor, followed by the inclusion of the factor, is the identity. -/
@[reassoc (attr := simp)]
theorem iteratedTensorProductDesc_id_comp_includeFactor (H : CommHopfAlgCat.{max u w} R) :
    (iteratedTensorProductDesc R _ fun _ : Unit ↦ 𝟙 H) ≫ includeFactor R (fun _ : Unit ↦ H) () =
      𝟙 _ :=
  iteratedTensorProduct_hom_ext R _ fun _ ↦ by
    rw [includeFactor_iteratedTensorProductDesc_assoc, Category.id_comp, Category.comp_id]

/-- For any finite family, the maps from its factors form a coproduct cocone.
For an empty family this exhibits the group algebra of `PUnit` as an initial object. -/
noncomputable def iteratedTensorProductIsColimit
    (H : ι → CommHopfAlgCat.{max u w} R) :
    Limits.IsColimit (Limits.Cofan.mk (iteratedTensorProduct R H) (includeFactor R H)) :=
  Limits.Cofan.IsColimit.mk _ (fun s ↦ iteratedTensorProductDesc R H s.inj)
    (fun s ↦ includeFactor_iteratedTensorProductDesc R H s.inj)
    (fun s _ h ↦ iteratedTensorProduct_hom_ext R H fun i ↦
      (h i).trans (includeFactor_iteratedTensorProductDesc R H s.inj i).symm)

/-- Evaluating a point of the represented product gives a tuple of points of its factors. -/
noncomputable def iteratedTensorProductPointsMulEquiv (A : CommAlgCat.{v} R)
    (H : ι → CommHopfAlgCat.{max u w} R) :
    HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A ≃*
      (∀ i, HopfAlgebra.points (R := R) (H := H i) A) :=
  (FinTensor.finiteProductPointsMulEquiv R A _).trans
    (MulEquiv.piCongrLeft (fun i => HopfAlgebra.points (R := R) (H := H i) A)
      (Finite.equivFin ι).symm)

/-- Evaluating the tuple at one factor is restriction along the corresponding coordinate
inclusion. -/
theorem iteratedTensorProductPointsMulEquiv_apply (A : CommAlgCat.{v} R)
    (H : ι → CommHopfAlgCat.{max u w} R)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H p i =
      ((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  obtain ⟨j, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  rw [includeFactor_equivFin]
  let e := (Finite.equivFin ι).symm
  let q := FinTensor.finiteProductPointsMulEquiv R A (fun j => H (e j)) p
  exact (MulEquiv.piCongrLeft_apply_apply (fun i => HopfAlgebra.points (R := R) (H := H i) A)
    e q j).trans (FinTensor.finiteProductPointsMulEquiv_apply R A _ p j)

/-- The coordinate `i` of a point of a finite product of affine groups is its image under the
projection to the factor `i`. -/
@[simp]
theorem iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain (A : CommAlgCat.{v} R)
    (H : ι → CommHopfAlgCat.{max u w} R)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H p i =
      BialgHom.mapDomain (includeFactor R H i).hom p := by
  rw [iteratedTensorProductPointsMulEquiv_apply,
    ← TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map]

/-- Changing the coefficient algebra of a product point changes each of its coordinates
by the same algebra map. -/
theorem iteratedTensorProductPointsMulEquiv_mapValue
    (H : ι → CommHopfAlgCat.{max u w} R)
    {A : Type v} {B : Type v'} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) (CommAlgCat.of R A))
    (i : ι) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R B) H
        (AlgHom.mapValue (H := iteratedTensorProduct R H) φ p) i =
      AlgHom.mapValue (H := H i) φ
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H p i) := by
  rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain,
    iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain, BialgHom.mapDomain_mapValue_apply]

/-- Restricting the product point built from a tuple recovers the chosen entry. -/
@[simp↓] theorem includeFactor_iteratedTensorProductPointsMulEquiv_symm (A : CommAlgCat.{v} R)
    (H : ι → CommHopfAlgCat.{max u w} R)
    (p : ∀ i, HopfAlgebra.points (R := R) (H := H i) A) (i : ι) :
    ((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map (includeFactor R H i).op).app A
      ((iteratedTensorProductPointsMulEquiv R A H).symm p) = p i := by
  rw [← iteratedTensorProductPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Precomposition of a tuple point with a coordinate inclusion reads that factor. -/
@[simp↓] theorem mapDomain_iteratedTensorProductPointsMulEquiv_symm (A : CommAlgCat.{v} R)
    (H : ι → CommHopfAlgCat.{max u w} R)
    (p : ∀ i, HopfAlgebra.points (R := R) (H := H i) A) (i : ι) :
    BialgHom.mapDomain ((includeFactor R H i).hom)
      ((iteratedTensorProductPointsMulEquiv R A H).symm p) = p i := by
  refine Eq.trans ?_ (includeFactor_iteratedTensorProductPointsMulEquiv_symm R A H p i)
  exact TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map _ _ _

/-- The components of a point composed with `iteratedTensorProductDesc` are the composites of the
point with the maps on the factors. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductDesc
    (A : CommAlgCat.{v} R) (H : ι → CommHopfAlgCat.{max u w} R) {L : CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ L) (p : HopfAlgebra.points (R := R) (H := L) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H
        (BialgHom.mapDomain (iteratedTensorProductDesc R H f).hom p) i =
      BialgHom.mapDomain (f i).hom p := by
  rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain,
    ← includeFactor_iteratedTensorProductDesc R H f i, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The tuple of the images of one point `a` under the maps that a family `φ i : H i ⟶ L` induces on
points is the image of `a` under the map that `iteratedTensorProductDesc R H φ` induces. -/
theorem iteratedTensorProductPointsMulEquiv_symm_mapDomain (A : CommAlgCat.{v} R)
    (H : ι → CommHopfAlgCat.{max u w} R) {L : CommHopfAlgCat.{max u w} R} (φ : ∀ i, H i ⟶ L)
    (a : HopfAlgebra.points (R := R) (H := L) A) :
    (iteratedTensorProductPointsMulEquiv R A H).symm
        (fun i ↦ BialgHom.mapDomain (A := A) (φ i).hom a) =
      BialgHom.mapDomain (A := A) (iteratedTensorProductDesc R H φ).hom a :=
  (MulEquiv.symm_apply_eq _).mpr (funext fun i ↦
    (iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductDesc R A H φ a i).symm)

section OfIso

variable {R} {H : ι → CommHopfAlgCat.{max u w} R} (A : Type v) [CommRing A] [Algebra R A]
  {G : CommHopfAlgCat.{max u w} R} (e : iteratedTensorProduct R H ≅ G)

/-- **The points of a group that is isomorphic to a product**: an isomorphism `e` of the coordinate
rings, so an isomorphism `G ≅ ∏ i, G i` of affine groups, identifies `G(A)` with the product of the
groups `G i (A)`. -/
noncomputable def piPointsEquivOfIso : WithConv (G →ₐ[R] A) ≃* ∀ i, WithConv (H i →ₐ[R] A) :=
  (ofIso e).mapDomainMulEquiv.trans (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H)

@[simp]
theorem piPointsEquivOfIso_apply (x : WithConv (G →ₐ[R] A)) (i : ι) :
    piPointsEquivOfIso A e x i =
      BialgHom.mapDomain (includeFactor R H i).hom (BialgHom.mapDomain e.hom.hom x) := by
  rw [piPointsEquivOfIso, MulEquiv.trans_apply, BialgEquiv.mapDomainMulEquiv_apply,
    iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain, TauCeti.CommHopfAlgCat.coe_ofIso]

/-- The point of `G` with the components `y i` is the image of the point of the product with these
components. This is not a simp lemma: it would rewrite the inverse before
`MulEquiv.apply_symm_apply` applies. -/
theorem piPointsEquivOfIso_symm_apply (y : ∀ i, WithConv (H i →ₐ[R] A)) :
    (piPointsEquivOfIso A e).symm y = BialgHom.mapDomain e.inv.hom
      ((iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H).symm y) := by
  refine (MulEquiv.symm_apply_eq _).2 (funext fun i ↦ ?_)
  rw [piPointsEquivOfIso_apply, ← MonoidHom.comp_apply (BialgHom.mapDomain e.hom.hom),
    ← BialgHom.mapDomain_comp, ← hom_comp, e.hom_inv_id,
    TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]
  exact (mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R A) H y i).symm

end OfIso

end CommHopfAlgCat

/-! ### Tuples of values of a homomorphism to the points of a group -/

namespace MonoidHom

open CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
  {H : CommHopfAlgCat.{max u w} R} {Γ : Type*} [Monoid Γ] (φ : Γ →* WithConv (H →ₐ[R] A))
  {I : Type*} [Finite I]

variable (I) in
/-- Let `G` be the affine group with coordinate Hopf algebra `H`, and let `φ` be a homomorphism from
`Γ` to the group `G(A)`. This is the homomorphism from `I → Γ` to `G^I(A)` that sends a tuple `γ` to
the point with the components `φ (γ i)`. -/
noncomputable def pointPower : (I → Γ) →* WithConv (tensorPower R H I →ₐ[R] A) :=
  (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) fun _ : I ↦ H).symm.toMonoidHom.comp
    (φ.compLeft I)

/-- The point `φ.pointPower I γ` is the point of the tuple of the `φ (γ i)`. -/
theorem pointPower_apply (γ : I → Γ) :
    φ.pointPower I γ = (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A)
      fun _ : I ↦ H).symm fun i ↦ φ (γ i) :=
  (rfl)

/-- On the factor `i` of the power, the point of a tuple `γ` is the point `φ (γ i)`. -/
@[simp↓]
theorem mapDomain_includeFactor_pointPower (γ : I → Γ) (i : I) :
    BialgHom.mapDomain (includeFactor R (fun _ : I ↦ H) i).hom (φ.pointPower I γ) = φ (γ i) := by
  rw [pointPower_apply]
  exact mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R A) _ _ i

end MonoidHom
